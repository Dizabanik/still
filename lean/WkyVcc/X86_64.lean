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
  | .alu op is64 =>
      let pre : List UInt8 := if is64 then [0x48] else []
      match op with
      | .add  => pre ++ [0x01, 0xc8]
      | .sub  => pre ++ [0x29, 0xc8]
      | .imul => pre ++ [0x0f, 0xaf, 0xc1]
      | .and  => pre ++ [0x21, 0xc8]
      | .or   => pre ++ [0x09, 0xc8]
      | .xor  => pre ++ [0x31, 0xc8]
      | .shl  => pre ++ [0xd3, 0xe0]
      | .shr  => pre ++ [0xd3, 0xe8]
      | .sar  => pre ++ [0xd3, 0xf8]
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

end WkyVcc
