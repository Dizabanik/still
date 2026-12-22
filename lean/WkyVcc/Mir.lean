/-!
# WkyVcc.Mir — Formal Operational Semantics of Flat `wky_mir`

Zero-sorry, standard-axiom operational semantics for the straight-line scalar
verified fragment of Whisky's flat `wky_mir` IR.
-/

namespace WkyVcc

inductive MirBinOp where
  | add | sub | mul | and | or | xor | shl | shr
  deriving DecidableEq, Repr

inductive MirCmpOp where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr

inductive MirInst where
  | constInt (dst : Nat) (val : BitVec 64)
  | constBool (dst : Nat) (val : Bool)
  | copy (dst src : Nat)
  | binop (op : MirBinOp) (is32 : Bool) (isSigned : Bool) (dst lhs rhs : Nat)
  | cmp (op : MirCmpOp) (is32 : Bool) (dst lhs rhs : Nat)
  deriving DecidableEq, Repr

structure MirFunc where
  name        : String
  paramCount  : Nat
  localCount  : Nat
  isSecret    : Bool
  isVoid      : Bool
  paramLocals : List Nat
  insts       : List MirInst
  retLocal    : Option Nat
  deriving DecidableEq, Repr

/-- Functional local variable environment: local index → 64-bit register/slot value. -/
abbrev MirEnv := Nat → BitVec 64

def MirEnv.set (env : MirEnv) (k : Nat) (v : BitVec 64) : MirEnv :=
  fun i => if i == k then v else env i

/-- Exact 32-bit/64-bit BitVec ALU semantics matching ARM64 & x86-64 hardware. -/
def evalBinop (op : MirBinOp) (is32 : Bool) (isSigned : Bool)
    (a b : BitVec 64) : BitVec 64 :=
  if is32 then
    let a32 : BitVec 32 := a.truncate 32
    let b32 : BitVec 32 := b.truncate 32
    let sh32 : Nat := (b32.toNat) % 32
    let r32 : BitVec 32 := match op with
      | .add => a32 + b32
      | .sub => a32 - b32
      | .mul => a32 * b32
      | .and => a32 &&& b32
      | .or  => a32 ||| b32
      | .xor => a32 ^^^ b32
      | .shl => a32 <<< sh32
      | .shr => if isSigned then BitVec.sshiftRight a32 sh32 else a32 >>> sh32
    r32.zeroExtend 64
  else
    let sh64 : Nat := (b.toNat) % 64
    match op with
    | .add => a + b
    | .sub => a - b
    | .mul => a * b
    | .and => a &&& b
    | .or  => a ||| b
    | .xor => a ^^^ b
    | .shl => a <<< sh64
    | .shr => if isSigned then BitVec.sshiftRight a sh64 else a >>> sh64

/-- Exact 32-bit/64-bit comparison semantics producing `1#64` (true) or `0#64` (false). -/
def evalCmpBool (op : MirCmpOp) (is32 : Bool) (a b : BitVec 64) : Bool :=
  if is32 then
    let a32 : BitVec 32 := a.truncate 32
    let b32 : BitVec 32 := b.truncate 32
    match op with
    | .eq  => a32 == b32
    | .ne  => a32 != b32
    | .ult => decide (a32 < b32)
    | .ule => decide (a32 ≤ b32)
    | .ugt => decide (b32 < a32)
    | .uge => decide (b32 ≤ a32)
    | .slt => BitVec.slt a32 b32
    | .sle => BitVec.sle a32 b32
    | .sgt => BitVec.slt b32 a32
    | .sge => BitVec.sle b32 a32
  else
    match op with
    | .eq  => a == b
    | .ne  => a != b
    | .ult => decide (a < b)
    | .ule => decide (a ≤ b)
    | .ugt => decide (b < a)
    | .uge => decide (b ≤ a)
    | .slt => BitVec.slt a b
    | .sle => BitVec.sle a b
    | .sgt => BitVec.slt b a
    | .sge => BitVec.sle b a

def evalCmp (op : MirCmpOp) (is32 : Bool) (a b : BitVec 64) : BitVec 64 :=
  if evalCmpBool op is32 a b then 1#64 else 0#64

def evalMirInst (env : MirEnv) : MirInst → MirEnv
  | .constInt dst v => env.set dst v
  | .constBool dst b => env.set dst (if b then 1#64 else 0#64)
  | .copy dst src => env.set dst (env src)
  | .binop op is32 isSigned dst lhs rhs =>
      env.set dst (evalBinop op is32 isSigned (env lhs) (env rhs))
  | .cmp op is32 dst lhs rhs =>
      env.set dst (evalCmp op is32 (env lhs) (env rhs))

def evalMirInsts (env : MirEnv) (insts : List MirInst) : MirEnv :=
  insts.foldl evalMirInst env

@[simp] theorem evalMirInsts_nil (env : MirEnv) : evalMirInsts env [] = env := rfl
@[simp] theorem evalMirInsts_cons (env : MirEnv) (i : MirInst) (rest : List MirInst) :
    evalMirInsts env (i :: rest) = evalMirInsts (evalMirInst env i) rest := rfl

def initMirEnv (paramLocals : List Nat) (args : List (BitVec 64)) : MirEnv :=
  (paramLocals.zip args).foldl (fun e (lid, v) => e.set lid v) (fun _ => 0#64)

def evalMirFunc (fn : MirFunc) (args : List (BitVec 64)) : BitVec 64 :=
  let env0 := initMirEnv fn.paramLocals args
  let env1 := evalMirInsts env0 fn.insts
  if fn.isVoid then
    0#64
  else
    match fn.retLocal with
    | some lid => env1 lid
    | none => 0#64

/-- Well-formedness predicate for a single-block straight-line `MirFunc`. -/
def mirInstInBounds (lc : Nat) : MirInst → Bool
  | .constInt dst _ => dst < lc
  | .constBool dst _ => dst < lc
  | .copy dst src => dst < lc && src < lc
  | .binop _ _ _ dst lhs rhs => dst < lc && lhs < lc && rhs < lc
  | .cmp _ _ dst lhs rhs => dst < lc && lhs < lc && rhs < lc

def mirFuncWf (fn : MirFunc) : Bool :=
  !fn.isVoid &&
  fn.paramCount ≤ 8 &&
  fn.paramLocals.length == fn.paramCount &&
  fn.localCount ≤ 48 &&
  fn.paramLocals.all (fun l => l < fn.localCount) &&
  fn.insts.all (mirInstInBounds fn.localCount) &&
  match fn.retLocal with
  | none => true
  | some r => r < fn.localCount

end WkyVcc
