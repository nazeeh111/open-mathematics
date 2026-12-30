import RAMBounds

/-! Elementary instructions for the strict arithmetic program.
Pairing wires is free. An instruction accumulates the charges for
its input expressions and charges one write for the result. Both
alternatives of a selection are charged. The arithmetic is total,
including the specified Lean division-by-zero convention. -/

namespace PalletLoading.Waste.RAM
variable {i j k : ℕ} {α β : Type} [Width α] [Width β]

abbrev N := Reg ℕ
abbrev Z := Reg ℤ
abbrev B := Reg Bool

def imm (n : ℕ) (lt : n<32 := by decide) : N 5 :=
  Reg.input n (by decide) lt

theorem bool_fit (g : Bool) (h : 0<i) : Fits i (mag g) := by
  cases g
  · exact nil_fit _
  · exact one_fit h

namespace Reg

def select (g : B i) (x : Reg α j) (y : Reg α k) : Reg α (i+j+k+1) :=
  ((g.pair x).pair y).op (if g.val then x.val else y.val) (by
    split
    · exact x.out.up (by omega)
    · exact y.out.up (by omega))

def both (x : B i) (y : B j) : B (i+j+1) :=
  (x.pair y).op (x.val && y.val) (bool_fit _ (Nat.succ_pos _))

def either (x : B i) (y : B j) : B (i+j+1) :=
  (x.pair y).op (x.val || y.val) (bool_fit _ (Nat.succ_pos _))

def eqN (x : N i) (y : N j) : B (i+j+1) :=
  (x.pair y).op (decide (x.val=y.val)) (bool_fit _ (Nat.succ_pos _))

def leN (x : N i) (y : N j) : B (i+j+1) :=
  (x.pair y).op (decide (x.val≤y.val)) (bool_fit _ (Nat.succ_pos _))

def ltN (x : N i) (y : N j) : B (i+j+1) :=
  (x.pair y).op (decide (x.val<y.val)) (bool_fit _ (Nat.succ_pos _))

def plus (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (x.val+y.val) (x.out.plus y.out)

def minus (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (x.val-y.val) ((x.out.down (Nat.sub_le _ _)).up (by omega))

def mul (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (x.val*y.val) ((x.out.times y.out).up (by omega))

def div (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (x.val/y.val) ((x.out.down (Nat.div_le_self _ _)).up (by omega))

def modulo (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (x.val%y.val) ((x.out.down (Nat.mod_le _ _)).up (by omega))

def lo (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (min x.val y.val) ((x.out.down (min_le_left _ _)).up (by omega))

def hi (x : N i) (y : N j) : N (i+j+1) :=
  (x.pair y).op (max x.val y.val)
    (max_lt (x.out.up (by omega : i≤i+j+1)) (y.out.up (by omega : j≤i+j+1)))

def dvdN (x : N i) (y : N j) := (y.modulo x).eqN (imm 0)

def toInt (x : N i) : Z (i+1) :=
  x.op (x.val:ℤ) (x.out.up (by omega))

def unsigned (x : Z i) : N (i+1) :=
  x.op x.val.toNat ((x.out.down (show x.val.toNat≤x.val.natAbs by omega)).up (by omega))

def addZ (x : Z i) (y : Z j) : Z (i+j+1) :=
  (x.pair y).op (x.val+y.val) (Fits.add x.out y.out)

def subZ (x : Z i) (y : Z j) : Z (i+j+1) :=
  (x.pair y).op (x.val-y.val) (Fits.sub x.out y.out)

def mulZ (x : Z i) (y : Z j) : Z (i+j+1) :=
  (x.pair y).op (x.val*y.val) ((Fits.mul x.out y.out).up (by omega))

def divZ (x : Z i) (y : Z j) : Z (i+j+1) :=
  (x.pair y).op (x.val/y.val) (Fits.div x.out y.out)

def modZ (x : Z i) (y : Z j) : Z (i+j+1) :=
  (x.pair y).op (x.val%y.val) (Fits.mod x.out y.out)

theorem dvd_eq (x : N i) (y : N j) : (x.dvdN y).val=true ↔ x.val∣y.val := by
  change decide (y.val%x.val=0)=true ↔ _
  rw [decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]

theorem eq_eq (x : N i) (y : N j) : (x.eqN y).val=true ↔ x.val=y.val :=
  by change decide (x.val=y.val)=true ↔ _; simp only [decide_eq_true_eq]

theorem le_eq (x : N i) (y : N j) : (x.leN y).val=true ↔ x.val≤y.val :=
  by change decide (x.val≤y.val)=true ↔ _; simp only [decide_eq_true_eq]

theorem lt_eq (x : N i) (y : N j) : (x.ltN y).val=true ↔ x.val<y.val :=
  by change decide (x.val<y.val)=true ↔ _; simp only [decide_eq_true_eq]

theorem both_eq (x : B i) (y : B j) : (x.both y).val=true ↔ x.val=true ∧ y.val=true :=
  by change (x.val && y.val)=true ↔ _; simp only [Bool.and_eq_true]

theorem either_eq (x : B i) (y : B j) : (x.either y).val=true ↔ x.val=true ∨ y.val=true :=
  by change (x.val || y.val)=true ↔ _; simp only [Bool.or_eq_true]

theorem select_eq (g : B i) (x : Reg α j) (y : Reg α k) :
    (g.select x y).val=(if g.val then x.val else y.val) := rfl

theorem widen_eq (x : Reg α i) (h : i≤j) : (x.widen h).val=x.val := rfl

#print axioms dvd_eq
#print axioms select_eq
#print axioms modZ
end Reg
end PalletLoading.Waste.RAM
