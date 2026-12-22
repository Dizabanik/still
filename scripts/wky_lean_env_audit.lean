import Lean
open Lean

/-!
Post-elaboration Lean 4 environment auditor for Whisky's `QED_LEAF` release gate.

Inspects the actual elaborated `.olean` `Environment` (loaded with
`loadExts := false` so untrusted `.olean` files cannot execute compiled
initializer hooks) for:
  1. Complete transitive axiom closure of every constant defined in any
     non-stdlib module in the candidate import closure.
     Allowed axioms ONLY: `propext`, `Quot.sound`, `Classical.choice`.
     Hard-bans `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`,
     `Lean.trustCompiler`, `_native.decide.ax_*`, and every custom axiom.
  2. Complete transitive compiled-execution ledger across all candidate modules
     (classified strictly by canonical `.olean` path inside `lean --print-libdir`,
     NEVER by module name prefix, so spoofed `Init/Cheat.lean` modules are audited):
       - `@[implemented_by]` (`Compiler.getImplementedBy?`)
       - `@[extern]` / `extern_spec` (`isExtern`, `getExternAttrData?`)
       - `@[csimp]` (`Compiler.CSimp.ext`)
       - `initialize` / `builtin_initialize` (`isIOUnitInitFn`,
         `isIOUnitRegularInitFn`, `isIOUnitBuiltinInitFn`,
         `getInitFnNameFor?`, `getBuiltinInitFnNameFor?`)
       - `unsafe` declarations (`ConstantInfo.isUnsafe`)
       - `partial` declarations (`ConstantInfo.isPartial`)

Usage:
  LEAN_PATH=... lean --run scripts/wky_lean_env_audit.lean <ModuleName>
-/

private def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def isUnderDir (pathStr dirStr : String) : Bool :=
  pathStr == dirStr || pathStr.startsWith (dirStr ++ "/")

private def isStdlibOLean (m : Name) (stdLibPrefix : String) : IO Bool := do
  try
    let oleanPath ← findOLean m
    let canon ← IO.FS.realPath oleanPath
    return isUnderDir canon.toString stdLibPrefix
  catch _ =>
    -- Fail closed: if the `.olean` cannot be resolved inside sysroot libdir,
    -- treat it as an untrusted candidate module and audit it in full.
    return false

private partial def collectAxiomsAux (env : Environment) (name : Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  if visited.contains name then
    (visited, axioms)
  else
    let visited := visited.insert name
    match env.find? name with
    | none => (visited, axioms)
    | some ci =>
      let axioms := match ci with
        | .axiomInfo _ => axioms.insert name
        | _ => axioms
      let deps := ci.getUsedConstantsAsSet
      deps.foldl (init := (visited, axioms)) fun (v, a) d =>
        collectAxiomsAux env d v a

private partial def stripLambdas : Expr → Expr
  | .lam _ _ body _ => stripLambdas body
  | e => e

/-- Lean 4.37 automatically synthesizes `T.ctorIdx` with `@[implemented_by T.ctorIdx._impl]`
    for every `inductive T`, where `T.ctorIdx._impl` is an `unsafe def` whose body is strictly
    `fun ... (x : T ...) => getObjTagNat T x`. Allow ONLY that exact compiler-synthesized shape
    so ordinary inductive types audit cleanly while rejecting any forged `ctorIdx._impl` or
    user-supplied `unsafe` / `@[implemented_by]`. -/
private def isGenuineCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName, env.find? name with
    | some (.inductInfo _), some ci =>
      match ci with
      | .defnInfo d =>
        if !ci.isUnsafe then false
        else
          let body := stripLambdas d.value
          let fn := body.getAppFn
          let args := body.getAppArgs
          match args.toList with
          | [tyArg, .bvar 0] =>
            fn.isConstOf `getObjTagNat &&
            tyArg.getAppFn.isConstOf indName &&
            tyArg.getAppArgs.all (fun a => a.isBVar)
          | _ => false
      | _ => false
    | _, _ => false
  | _ => false

private def isGenuineCtorIdx (env : Environment) (name tgt : Name) : Bool :=
  match name with
  | .str indName "ctorIdx" =>
    tgt == Name.str name "_impl" &&
    (match env.find? indName with | some (.inductInfo _) => true | _ => false) &&
    isGenuineCtorIdxImpl env tgt
  | _ => false

private def checkCompiledExec (env : Environment) (name : Name) : List String := Id.run do
  let mut errs : List String := []
  match name with
  | .str _ "_unsafe_rec" =>
    errs := errs.concat s!"unsafe_rec_hijack:{name}"
  | .str _ "_impl" =>
    if !isGenuineCtorIdxImpl env name then
      errs := errs.concat s!"impl_hijack:{name}"
  | .str _ "_boxed" =>
    errs := errs.concat s!"boxed_hijack:{name}"
  | .str _ "_redArg" =>
    errs := errs.concat s!"redarg_hijack:{name}"
  | .str _ "_cstage1" =>
    errs := errs.concat s!"cstage1_hijack:{name}"
  | .str _ "_cstage2" =>
    errs := errs.concat s!"cstage2_hijack:{name}"
  | .str _ "_sunfold" =>
    errs := errs.concat s!"sunfold_hijack:{name}"
  | _ => pure ()
  if let some tgt := Compiler.getImplementedBy? env name then
    if !isGenuineCtorIdx env name tgt then
      errs := errs.concat s!"implemented_by:{name}->{tgt}"
  if isExtern env name || (getExternAttrData? env name).isSome then
    errs := errs.concat s!"extern:{name}"
  if let some expSym := getExportNameFor? env name then
    errs := errs.concat s!"export:{name}->{expSym}"
  if isIOUnitInitFn env name || isIOUnitRegularInitFn env name ||
     isIOUnitBuiltinInitFn env name || (getInitFnNameFor? env name).isSome ||
     (getBuiltinInitFnNameFor? env name).isSome then
    errs := errs.concat s!"initialize:{name}"
  if let some ci := env.find? name then
    if ci.isUnsafe && !isGenuineCtorIdxImpl env name then
      errs := errs.concat s!"unsafe:{name}"
    if ci.isPartial then
      errs := errs.concat s!"partial:{name}"
    for dep in ci.getUsedConstantsAsSet do
      if dep.getRoot == `IO || dep.getRoot == `System then
        errs := errs.concat s!"forbidden_io:{name}->{dep}"
      if dep == ``dbgTrace || dep == ``dbgTraceVal || dep == ``dbgTraceIfShared ||
         dep.toString.startsWith "dbgTrace" then
        errs := errs.concat s!"forbidden_dbg:{name}->{dep}"
  let csimpState := Compiler.CSimp.ext.getState env
  if csimpState.map.contains name then
    errs := errs.concat s!"csimp:{name}"
  return errs

def main (args : List String) : IO UInt32 := do
  let modNameStr ← match args with
    | [m] => pure m
    | _ =>
      IO.eprintln "usage: wky_lean_env_audit.lean <ModuleName>"
      return 2
  let parts := modNameStr.splitOn "."
  let modName := parts.foldl (init := Name.anonymous) Name.mkStr
  let sysroot ← findSysroot
  let stdLibCanon ← IO.FS.realPath (sysroot / "lib" / "lean")
  let stdLibPrefix := stdLibCanon.toString
  initSearchPath sysroot
  -- Explicitly set `loadExts := false` so auditing an untrusted `.olean`
  -- never executes compiled environment-extension initializer hooks.
  let env ← try
    importModules #[{ module := modName }] {} (loadExts := false)
  catch e =>
    IO.eprintln s!"AUDIT_FAIL load_error {e}"
    return 1

  let mut logicalViolations : List String := []
  let mut compiledViolations : List String := []
  let mut visited : NameSet := {}
  let mut seenAxioms : NameSet := {}
  let mut modulesChecked : Nat := 0
  let mut constsChecked : Nat := 0

  for i in [:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[i]!
    if (← isStdlibOLean mname stdLibPrefix) then continue
    modulesChecked := modulesChecked + 1
    let mdata := env.header.moduleData[i]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.getRoot == `Lean then
        compiledViolations := compiledViolations.concat s!"[{mname}] forbidden_import:{imp.module}"
    for cname in mdata.constNames do
      constsChecked := constsChecked + 1
      let (v', a') := collectAxiomsAux env cname visited seenAxioms
      visited := v'
      seenAxioms := a'
      for e in checkCompiledExec env cname do
        compiledViolations := compiledViolations.concat s!"[{mname}] {e}"
    let csimpState := Compiler.CSimp.ext.getState env
    for (fromNm, entry) in csimpState.map.toList do
      if let some idx := env.getModuleIdxFor? fromNm then
        if env.header.moduleNames[idx]! == mname then
          compiledViolations := compiledViolations.concat s!"[{mname}] csimp_from:{fromNm}->{entry.toDeclName}"
      if let some idx := env.getModuleIdxFor? entry.toDeclName then
        if env.header.moduleNames[idx]! == mname then
          compiledViolations := compiledViolations.concat s!"[{mname}] csimp_to:{fromNm}->{entry.toDeclName}"

  for ax in seenAxioms.toList do
    if !allowedAxioms.contains ax then
      logicalViolations := logicalViolations.concat s!"axiom:{ax}"

  if !logicalViolations.isEmpty then
    for v in logicalViolations do
      IO.eprintln s!"AUDIT_LOGICAL_FAIL {v}"
  if !compiledViolations.isEmpty then
    for v in compiledViolations do
      IO.eprintln s!"AUDIT_COMPILED_FAIL {v}"
  if !logicalViolations.isEmpty || !compiledViolations.isEmpty then
    return 1

  IO.println s!"AUDIT_OK modules={modulesChecked} consts={constsChecked} axioms={seenAxioms.toList.length}"
  return 0
