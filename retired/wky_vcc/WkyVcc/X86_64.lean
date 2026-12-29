import WkyVcc.Mir

/-!
# WkyVcc.X86_64 — Formal x86-64 SysV ISA Model & Exact Byte Encoder

Matches `src/backend/wky_vcc.c` x86-64 encodings bit-for-bit, with DOITM `lfence`,
stack-slot zeroing, caller-saved GPR scrubbing, and exact operational semantics.
-/

namespace WkyVcc

inductive X86AluOp where
  | add | sub | imul | and | or | xor | shl | shr | sar
  deriving DecidableEq, Repr

inductive X86Cond where
  | e | ne | b | be | a | ae | l | le | g | ge
  deriving DecidableEq, Repr

def X86Cond.setOpcode : X86Cond → UInt8
  | .e  => 0x94 | .ne => 0x95 | .b  => 0x92 | .be => 0x96
  | .a  => 0x97 | .ae => 0x93 | .l  => 0x9c | .le => 0x9e
  | .g  => 0x9f | .ge => 0x9d

inductive X86Insn where
  | pushRbp
  | movRbpRsp
  | subRsp (imm32 : UInt32)
  | addRsp (imm32 : UInt32)
  | popRbp
  | lfence
  | storeRbp (reg : UInt8) (slot : Nat)   -- mov [rbp - 8*(slot+1)], reg
  | loadRbp  (reg : UInt8) (slot : Nat)   -- mov reg, [rbp - 8*(slot+1)]
  | zeroRbp  (slot : Nat)                 -- mov qword ptr [rbp - 8*(slot+1)], 0
  | movImm64 (reg : UInt8) (val : BitVec 64)
  | xorZero  (reg : UInt8)                -- xor r64, r64
  | movRR    (is64 : Bool) (dst src : UInt8) -- mov dst, src
  | aluRR    (op : X86AluOp) (is64 : Bool) (dst src : UInt8) -- op dst, src
  | alu      (op : X86AluOp) (is64 : Bool) -- dst=rax(0), src=rcx(1)
  | cmpRaxRcx (is64 : Bool)
  | setccMovzx (cond : X86Cond)           -- setcc al; movzx rax, al
  | ret
  deriving DecidableEq, Repr

private def u32Le (v : UInt32) : List UInt8 :=
  [ (v &&& 0xff).toUInt8,
    ((v >>> 8) &&& 0xff).toUInt8,
    ((v >>> 16) &&& 0xff).toUInt8,
    ((v >>> 24) &&& 0xff).toUInt8 ]

private def u64Le (v : BitVec 64) : List UInt8 :=
  let lo : UInt32 := (v.truncate 32).toNat.toUInt32
  let hi : UInt32 := ((v >>> 32).truncate 32).toNat.toUInt32
  u32Le lo ++ u32Le hi

private def x86Rex (w r x b : Bool) : UInt8 :=
  (0x40 : UInt8) ||| (if w then (8 : UInt8) else 0) ||| (if r then (4 : UInt8) else 0) |||
    (if x then (2 : UInt8) else 0) ||| (if b then (1 : UInt8) else 0)

private def slotDisp32 (slot : Nat) : UInt32 :=
  (0 : UInt32) - (8 * (slot + 1)).toUInt32

/-- Exact x86-64 byte encoder matching `src/backend/wky_vcc.c` byte-for-byte. -/
def encodeX86 : X86Insn → List UInt8
  | .pushRbp => [0x55]
  | .movRbpRsp => [0x48, 0x89, 0xe5]
  | .subRsp imm32 => [0x48, 0x81, 0xec] ++ u32Le imm32
  | .addRsp imm32 => [0x48, 0x81, 0xc4] ++ u32Le imm32
  | .popRbp => [0x5d]
  | .lfence => [0x0f, 0xae, 0xe8]
  | .storeRbp reg slot =>
      [x86Rex true (reg ≥ 8) false false, 0x89, (0x85 : UInt8) ||| ((reg &&& 7) <<< 3)] ++ u32Le (slotDisp32 slot)
  | .loadRbp reg slot =>
      [x86Rex true (reg ≥ 8) false false, 0x8b, (0x85 : UInt8) ||| ((reg &&& 7) <<< 3)] ++ u32Le (slotDisp32 slot)
  | .zeroRbp slot =>
      [0x48, 0xc7, 0x85] ++ u32Le (slotDisp32 slot) ++ [0x00, 0x00, 0x00, 0x00]
  | .movImm64 reg val =>
      [x86Rex true false false (reg ≥ 8), (0xb8 : UInt8) + (reg &&& 7)] ++ u64Le val
  | .xorZero reg =>
      let hi := reg ≥ 8
      [x86Rex true hi false hi, 0x31, (0xc0 : UInt8) ||| ((reg &&& 7) <<< 3) ||| (reg &&& 7)]
  | .movRR is64 dst src =>
      let needRex := is64 || dst ≥ 8 || src ≥ 8
      (if needRex then [x86Rex is64 (src ≥ 8) false (dst ≥ 8)] else []) ++
      ([(0x89 : UInt8), (0xc0 : UInt8) ||| ((src &&& 7) <<< 3) ||| (dst &&& 7)] : List UInt8)
  | .aluRR op is64 dst src =>
      let needRex := is64 || dst ≥ 8 || src ≥ 8
      let pre : List UInt8 := if needRex then [x86Rex is64 (src ≥ 8) false (dst ≥ 8)] else []
      let modrm : UInt8 := (0xc0 : UInt8) ||| ((src &&& 7) <<< 3) ||| (dst &&& 7)
      let mov32 : List UInt8 := [(0x89 : UInt8), (0xc0 : UInt8) ||| ((dst &&& 7) <<< 3) ||| (dst &&& 7)]
      match op with
      | .add  => pre ++ [0x01, modrm]
      | .sub  => pre ++ [0x29, modrm]
      | .imul =>
          let ipre : List UInt8 := if needRex then [x86Rex is64 (dst ≥ 8) false (src ≥ 8)] else []
          ipre ++ [(0x0f : UInt8), 0xaf, (0xc0 : UInt8) ||| ((dst &&& 7) <<< 3) ||| (src &&& 7)]
      | .and  => pre ++ [0x21, modrm]
      | .or   => pre ++ [0x09, modrm]
      | .xor  => pre ++ [0x31, modrm]
      | .shl  => (if is64 then pre else mov32) ++ [0xd3, (0xe0 : UInt8) ||| (dst &&& 7)]
      | .shr  => (if is64 then pre else mov32) ++ [0xd3, (0xe8 : UInt8) ||| (dst &&& 7)]
      | .sar  => (if is64 then pre else mov32) ++ [0xd3, (0xf8 : UInt8) ||| (dst &&& 7)]
  | .alu op is64 =>
      let pre : List UInt8 := if is64 then [0x48] else []
      match op with
      | .add  => pre ++ [0x01, 0xc8]
      | .sub  => pre ++ [0x29, 0xc8]
      | .imul => pre ++ [0x0f, 0xaf, 0xc1]
      | .and  => pre ++ [0x21, 0xc8]
      | .or   => pre ++ [0x09, 0xc8]
      | .xor  => pre ++ [0x31, 0xc8]
      -- On x86-64, 32-bit `shl/shr/sar eax, cl` is a no-op when `(cl & 31) == 0`
      -- and does NOT clear bits [63:32] of RAX unless preceded by `mov eax, eax`.
      | .shl  => (if is64 then [0x48] else [0x89, 0xc0]) ++ [0xd3, 0xe0]
      | .shr  => (if is64 then [0x48] else [0x89, 0xc0]) ++ [0xd3, 0xe8]
      | .sar  => (if is64 then [0x48] else [0x89, 0xc0]) ++ [0xd3, 0xf8]
  | .cmpRaxRcx is64 =>
      (if is64 then [0x48] else []) ++ [0x39, 0xc8]
  | .setccMovzx cond =>
      [0x0f, cond.setOpcode, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ret => [0xc3]

def encodeX86InsnList (insns : List X86Insn) : List (List UInt8) :=
  insns.map encodeX86

def encodeX86Bytes (insns : List X86Insn) : List UInt8 :=
  insns.flatMap encodeX86

theorem encodeX86Bytes_eq_of_insns (insns : List X86Insn) (chunks : List (List UInt8))
    (h : encodeX86InsnList insns = chunks) :
    encodeX86Bytes insns = chunks.flatten := by
  cases h
  simp only [encodeX86Bytes, encodeX86InsnList]
  induction insns with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

structure X86Flags where
  is32 : Bool
  lhs  : BitVec 64
  rhs  : BitVec 64
  deriving DecidableEq

structure X86State where
  regs   : Nat → BitVec 64
  slots  : Nat → BitVec 64
  flags  : X86Flags
  lfenced : Bool
  halted : Bool

def X86State.setReg (s : X86State) (r : Nat) (v : BitVec 64) : X86State :=
  { s with regs := fun k => if k == r then v else s.regs k }

def X86State.setSlot (s : X86State) (slot : Nat) (v : BitVec 64) : X86State :=
  { s with slots := fun k => if k == slot then v else s.slots k }

def evalX86Alu (op : X86AluOp) (is64 : Bool) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add  => evalBinop .add (!is64) false a b
  | .sub  => evalBinop .sub (!is64) false a b
  | .imul => evalBinop .mul (!is64) false a b
  | .and  => evalBinop .and (!is64) false a b
  | .or   => evalBinop .or  (!is64) false a b
  | .xor  => evalBinop .xor (!is64) false a b
  | .shl  => evalBinop .shl (!is64) false a b
  | .shr  => evalBinop .shr (!is64) false a b
  | .sar  => evalBinop .shr (!is64) true  a b

def evalX86Cond (f : X86Flags) : X86Cond → Bool
  | .e  => evalCmpBool .eq  f.is32 f.lhs f.rhs
  | .ne => evalCmpBool .ne  f.is32 f.lhs f.rhs
  | .b  => evalCmpBool .ult f.is32 f.lhs f.rhs
  | .be => evalCmpBool .ule f.is32 f.lhs f.rhs
  | .a  => evalCmpBool .ugt f.is32 f.lhs f.rhs
  | .ae => evalCmpBool .uge f.is32 f.lhs f.rhs
  | .l  => evalCmpBool .slt f.is32 f.lhs f.rhs
  | .le => evalCmpBool .sle f.is32 f.lhs f.rhs
  | .g  => evalCmpBool .sgt f.is32 f.lhs f.rhs
  | .ge => evalCmpBool .sge f.is32 f.lhs f.rhs

def stepX86 (s : X86State) (insn : X86Insn) : X86State :=
  if s.halted then s
  else match insn with
  | .pushRbp | .movRbpRsp | .subRsp _ | .addRsp _ | .popRbp => s
  | .lfence => { s with lfenced := true }
  | .storeRbp reg slot => s.setSlot slot (s.regs reg.toNat)
  | .loadRbp reg slot => s.setReg reg.toNat (s.slots slot)
  | .zeroRbp slot => s.setSlot slot 0#64
  | .movImm64 reg val => s.setReg reg.toNat val
  | .xorZero reg => s.setReg reg.toNat 0#64
  | .movRR is64 dst src =>
      let v := s.regs src.toNat
      s.setReg dst.toNat (if is64 then v else (v.truncate 32).zeroExtend 64)
  | .aluRR op is64 dst src =>
      s.setReg dst.toNat (evalX86Alu op is64 (s.regs dst.toNat) (s.regs src.toNat))
  | .alu op is64 => s.setReg 0 (evalX86Alu op is64 (s.regs 0) (s.regs 1))
  | .cmpRaxRcx is64 => { s with flags := { is32 := !is64, lhs := s.regs 0, rhs := s.regs 1 } }
  | .setccMovzx cond => s.setReg 0 (if evalX86Cond s.flags cond then 1#64 else 0#64)
  | .ret => { s with halted := true }

def execX86 (s : X86State) (insns : List X86Insn) : X86State :=
  insns.foldl stepX86 s

@[simp] theorem execX86_nil (s : X86State) : execX86 s [] = s := rfl
@[simp] theorem execX86_cons (s : X86State) (i : X86Insn) (rest : List X86Insn) :
    execX86 s (i :: rest) = execX86 (stepX86 s i) rest := rfl

theorem execX86_append (s : X86State) (a b : List X86Insn) :
    execX86 s (a ++ b) = execX86 (execX86 s a) b :=
  List.foldl_append

def x86ArgReg : Nat → UInt8
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 1 | 4 => 8 | _ => 9

def initX86State (args : List (BitVec 64)) : X86State :=
  let regs0 : Nat → BitVec 64 := fun r =>
    if r == 7 then args.getD 0 0#64
    else if r == 6 then args.getD 1 0#64
    else if r == 2 then args.getD 2 0#64
    else if r == 1 then args.getD 3 0#64
    else if r == 8 then args.getD 4 0#64
    else if r == 9 then args.getD 5 0#64
    else 0#64
  { regs := regs0
    slots := fun _ => 0#64
    flags := { is32 := false, lhs := 0#64, rhs := 0#64 }
    lfenced := false
    halted := false }

def execX86Func (prog : List X86Insn) (args : List (BitVec 64)) : BitVec 64 :=
  (execX86 (initX86State args) prog).regs 0

private def readU32Le (arr : Array UInt8) (pos : Nat) : UInt32 :=
  (arr[pos]?.getD 0).toUInt32 |||
  ((arr[pos + 1]?.getD 0).toUInt32 <<< 8) |||
  ((arr[pos + 2]?.getD 0).toUInt32 <<< 16) |||
  ((arr[pos + 3]?.getD 0).toUInt32 <<< 24)

private def readBv64Le (arr : Array UInt8) (pos : Nat) : BitVec 64 :=
  let lo := readU32Le arr pos
  let hi := readU32Le arr (pos + 4)
  (BitVec.ofNat 64 lo.toNat) ||| ((BitVec.ofNat 64 hi.toNat) <<< 32)

private def slotFromDisp32 (d : UInt32) : Option Nat :=
  let neg : UInt32 := (0 : UInt32) - d
  if neg.toNat ≥ 8 && neg.toNat % 8 == 0 && neg.toNat ≤ 8 * 48 then
    some (neg.toNat / 8 - 1)
  else
    none

private def x86CondOfOpcode : UInt8 → Option X86Cond
  | 0x94 => some .e  | 0x95 => some .ne | 0x92 => some .b  | 0x96 => some .be
  | 0x97 => some .a  | 0x93 => some .ae | 0x9c => some .l  | 0x9e => some .le
  | 0x9f => some .g  | 0x9d => some .ge | _ => none

/-- Verified single-instruction x86-64 decoder for `wky-vcc` & `@asm_verified(x86_64, ...)` bytes. -/
def decodeX86One (arr : Array UInt8) (pos : Nat) : Option (X86Insn × Nat) :=
  if pos ≥ arr.size then none
  else
    let b0 := arr[pos]!
    if b0 == 0x55 then some (.pushRbp, 1)
    else if b0 == 0x5d then some (.popRbp, 1)
    else if b0 == 0xc3 then some (.ret, 1)
    else if b0 == 0x0f then
      if pos + 2 < arr.size && arr[pos + 1]! == 0xae && arr[pos + 2]! == 0xe8 then
        some (.lfence, 3)
      else if pos + 2 < arr.size && arr[pos + 1]! == 0xaf && (arr[pos + 2]! &&& 0xc0) == 0xc0 then
        let m := arr[pos + 2]!
        let dst := (m >>> 3) &&& 7
        let src := m &&& 7
        some (if dst == 0 && src == 1 then .alu .imul false else .aluRR .imul false dst src, 3)
      else if pos + 6 < arr.size && arr[pos + 2]! == 0xc0 &&
              arr[pos + 3]! == 0x48 && arr[pos + 4]! == 0x0f &&
              arr[pos + 5]! == 0xb6 && arr[pos + 6]! == 0xc0 then
        (x86CondOfOpcode arr[pos + 1]!).map (fun c => (.setccMovzx c, 7))
      else none
    else if b0 == 0x89 && pos + 3 < arr.size && arr[pos + 1]! == 0xc0 && arr[pos + 2]! == 0xd3 then
      let m := arr[pos + 3]!
      if m == 0xe0 then some (.alu .shl false, 4)
      else if m == 0xe8 then some (.alu .shr false, 4)
      else if m == 0xf8 then some (.alu .sar false, 4)
      else none
    else if (b0 &&& 0xf0) == 0x40 then
      if pos + 1 ≥ arr.size then none
      else
        let is64 := (b0 &&& 8) != 0
        let rexR : UInt8 := if (b0 &&& 4) != 0 then 8 else 0
        let rexB : UInt8 := if (b0 &&& 1) != 0 then 8 else 0
        let b1 := arr[pos + 1]!
        if b0 == 0x48 && b1 == 0x89 && pos + 2 < arr.size && arr[pos + 2]! == 0xe5 then
          some (.movRbpRsp, 3)
        else if b0 == 0x48 && b1 == 0x81 && pos + 6 < arr.size then
          let m := arr[pos + 2]!
          if m == 0xec then some (.subRsp (readU32Le arr (pos + 3)), 7)
          else if m == 0xc4 then some (.addRsp (readU32Le arr (pos + 3)), 7)
          else none
        else if b0 == 0x48 && b1 == 0xc7 && pos + 10 < arr.size && arr[pos + 2]! == 0x85 &&
                readU32Le arr (pos + 7) == 0 then
          (slotFromDisp32 (readU32Le arr (pos + 3))).map (fun sl => (.zeroRbp sl, 11))
        else if is64 && b1 ≥ 0xb8 && b1 ≤ 0xbf && pos + 9 < arr.size then
          some (.movImm64 ((b1 - 0xb8) ||| rexB) (readBv64Le arr (pos + 2)), 10)
        else if (b1 == 0x89 || b1 == 0x8b) && pos + 2 < arr.size then
          let m := arr[pos + 2]!
          if (m &&& 0xc7) == 0x85 && is64 && rexB == 0 && pos + 6 < arr.size then
            let reg := ((m >>> 3) &&& 7) ||| rexR
            (slotFromDisp32 (readU32Le arr (pos + 3))).map (fun sl =>
              (if b1 == 0x89 then .storeRbp reg sl else .loadRbp reg sl, 7))
          else if (m &&& 0xc0) == 0xc0 && b1 == 0x89 then
            let src := ((m >>> 3) &&& 7) ||| rexR
            let dst := (m &&& 7) ||| rexB
            some (.movRR is64 dst src, 3)
          else none
        else if b1 == 0x0f && pos + 3 < arr.size && arr[pos + 2]! == 0xaf && (arr[pos + 3]! &&& 0xc0) == 0xc0 then
          let m := arr[pos + 3]!
          let dst := ((m >>> 3) &&& 7) ||| rexR
          let src := (m &&& 7) ||| rexB
          some (if dst == 0 && src == 1 then .alu .imul is64 else .aluRR .imul is64 dst src, 4)
        else if pos + 2 < arr.size && (arr[pos + 2]! &&& 0xc0) == 0xc0 then
          let m := arr[pos + 2]!
          let src := ((m >>> 3) &&& 7) ||| rexR
          let dst := (m &&& 7) ||| rexB
          if b1 == 0x31 && is64 && src == dst then some (.xorZero dst, 3)
          else if b1 == 0x39 && dst == 0 && src == 1 then some (.cmpRaxRcx is64, 3)
          else if b1 == 0xd3 && dst == 0 then
            let sub := (m >>> 3) &&& 7
            if sub == 4 then some (.alu .shl is64, 3)
            else if sub == 5 then some (.alu .shr is64, 3)
            else if sub == 7 then some (.alu .sar is64, 3)
            else none
          else
            let op? : Option X86AluOp :=
              if b1 == 0x01 then some .add
              else if b1 == 0x29 then some .sub
              else if b1 == 0x21 then some .and
              else if b1 == 0x09 then some .or
              else if b1 == 0x31 then some .xor
              else none
            op?.map (fun op => (if dst == 0 && src == 1 then .alu op is64 else .aluRR op is64 dst src, 3))
        else none
    else if pos + 1 < arr.size && (arr[pos + 1]! &&& 0xc0) == 0xc0 then
      let m := arr[pos + 1]!
      let src := (m >>> 3) &&& 7
      let dst := m &&& 7
      if b0 == 0x89 then some (.movRR false dst src, 2)
      else if b0 == 0x39 && dst == 0 && src == 1 then some (.cmpRaxRcx false, 2)
      else
        let op? : Option X86AluOp :=
          if b0 == 0x01 then some .add
          else if b0 == 0x29 then some .sub
          else if b0 == 0x21 then some .and
          else if b0 == 0x09 then some .or
          else if b0 == 0x31 then some .xor
          else none
        op?.map (fun op => (if dst == 0 && src == 1 then .alu op false else .aluRR op false dst src, 2))
    else none

/-- Non-recursive (zero `_unsafe_rec`) verified x86-64 byte stream decoder. -/
def decodeX86Bytes (bs : List UInt8) : Option (List X86Insn) :=
  let arr := bs.toArray
  let init : Nat × Option (List X86Insn) := (0, some [])
  let (finalPos, res) := (List.range arr.size).foldl (fun st _ =>
    match st with
    | (pos, some revAcc) =>
        if pos ≥ arr.size then (pos, some revAcc)
        else match decodeX86One arr pos with
          | some (insn, len) =>
              if len == 0 then (pos, none) else (pos + len, some (insn :: revAcc))
          | none => (pos, none)
    | err => err) init
  match res with
  | some revAcc => if finalPos == arr.size then some revAcc.reverse else none
  | none => none

/-- Decidable hardware CT audit over decoded x86-64 instructions (`lfence` prefix + scrubbing). -/
def x86SecretCtOk (prog : List X86Insn) (lc : Nat) : Bool :=
  let hasLfencePrefix := match prog with
    | .lfence :: _ => true
    | .pushRbp :: .movRbpRsp :: .lfence :: _ => true
    | .pushRbp :: .movRbpRsp :: .subRsp _ :: .lfence :: _ => true
    | _ => false
  let allSlotsScrubbed := (List.range lc).all (fun li => prog.contains (X86Insn.zeroRbp li))
  let allGprsScrubbed := ([1, 2, 6, 7, 8, 9, 10, 11] : List UInt8).all (fun r => prog.contains (X86Insn.xorZero r))
  hasLfencePrefix && allSlotsScrubbed && allGprsScrubbed

end WkyVcc
