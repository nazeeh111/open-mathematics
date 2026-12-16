import LagNecessity

/-! Five actual pairs showing that no single parity test detects the
next digit of every 32-modular pair at 164. All five have regular masks. -/
namespace NoSingleTest
open Golay LagNecessity
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option Elab.async false

def Regular (x y : Row) : Prop :=
  ∃ h : Bool, ∀ i : Nat, i < 164 →
    (x i=y i ↔ if h then i<82 else i%2=0)

def At32 (x y : Row) : Prop := binary 164 x ∧ binary 164 y ∧ Regular x y ∧
    ∀ k : Nat, 0 < k → k < 164 → (corr 164 k x + corr 164 k y)%32 = 0

abbrev Bits := Fin 163 → Bool

def digits (x y : Row) : Bits := fun i =>
  decide ((corr 164 (i.val+1) x + corr 164 (i.val+1) y) % 64 ≠ 0)

def values (a : Example) : Bits := fun i => a.support.contains (i.val+1)

def shape (a : Example) (h : Bool) : Bool :=
  (List.range 164).all fun i =>
    decide (rowA a.x i=rowA a.y i ↔ if h then i<82 else i%2=0)

theorem witness (a : Example) (h : Bool)
    (good : passes 164 32 a = true) (agree : shape a h = true) :
    At32 (rowA a.x) (rowA a.y) ∧ digits (rowA a.x) (rowA a.y) = values a := by
  have property (i : Nat) (hi : i<163) := List.all_eq_true.mp good i
    (List.mem_range.mpr hi)
  refine ⟨⟨is_sign _ _, is_sign _ _, ⟨h,?_⟩,?_⟩,?_⟩
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp agree i (List.mem_range.mpr hi))
  · intro k pos lt
    have H := property (k-1) (by omega)
    simp only [show k-1+1=k by omega, score_corr,Bool.and_eq_true,
      decide_eq_true_eq] at H
    exact H.1
  · funext i
    have H := property i.val i.isLt
    simp only [score_corr,Bool.and_eq_true,beq_iff_eq] at H
    exact H.2

def ex0 : Example :=
  ⟨0xed29eb6d2b570f97c70fc0f1c160f17d4b6d794b7, 0x12d61492d4a8f06838f000f1c160f17d4b6d794b7,
    [2,10,14,16,24,26,28,30,34]⟩
theorem row0 : At32 (rowA ex0.x) (rowA ex0.y) ∧
    digits (rowA ex0.x) (rowA ex0.y) = values ex0 :=
  witness ex0 true (by decide +kernel) (by decide +kernel)

def ex1 : Example :=
  ⟨0x58975497a89b686768a774fbc4cbc73bf438043b0, 0xf23dfe3d0231c2cdc20dde516e616d915e92ae91a,
    [12,16,28,32,36,48,52,64,72]⟩
theorem row1 : At32 (rowA ex1.x) (rowA ex1.y) ∧
    digits (rowA ex1.x) (rowA ex1.y) = values ex1 :=
  witness ex1 false (by decide +kernel) (by decide +kernel)

def ex2 : Example :=
  ⟨0x591873562873a9db8fa5dcf5b713f64bec064b230, 0xf3b2d9fc82d90371250f765f1db95ce146ace189a,
    [2,10,12,14,16,18,20,22,30,32,36,38,42,46,48,50,52,54,64,72]⟩
theorem row2 : At32 (rowA ex2.x) (rowA ex2.y) ∧
    digits (rowA ex2.x) (rowA ex2.y) = values ex2 :=
  witness ex2 false (by decide +kernel) (by decide +kernel)

def ex3 : Example :=
  ⟨0x69696969694787878787a1e1e1e1e1f9696969696, 0x9696969696b87878787861e1e1e1e1f9696969696,
    [4,12,20,28,36]⟩
theorem row3 : At32 (rowA ex3.x) (rowA ex3.y) ∧
    digits (rowA ex3.x) (rowA ex3.y) = values ex3 :=
  witness ex3 true (by decide +kernel) (by decide +kernel)

def ex4 : Example :=
  ⟨0xffffff6fff666426666655555571554333a333333, 0x9000999bd9999995555571554333a333333,
    [4,12,16,18,22,24,26,28,34,36,38,42,46,50,54]⟩
theorem row4 : At32 (rowA ex4.x) (rowA ex4.y) ∧
    digits (rowA ex4.x) (rowA ex4.y) = values ex4 :=
  witness ex4 true (by decide +kernel) (by decide +kernel)

def xorBits (u v : Bits) : Bits := fun i => u i ^^ v i
def zero : Bits := fun _ => false

def total : Bits := xorBits (values ex0) (xorBits (values ex1)
  (xorBits (values ex2) (xorBits (values ex3) (values ex4))))

theorem cancel : total = zero := by
  have h : ∀ i : Fin 163, total i = false := by decide +kernel
  exact funext h

theorem impossible (f : Bits → Bool)
    (linear : ∀ u v, f (xorBits u v) = (f u ^^ f v)) :
    ¬ ∀ x y : Row, At32 x y → f (digits x y) = true := by
  intro all
  have test (a : Example)
      (h : At32 (rowA a.x) (rowA a.y) ∧
        digits (rowA a.x) (rowA a.y) = values a) : f (values a) = true :=
    h.2 ▸ all _ _ h.1
  have h0 := linear zero zero
  have zz : xorBits zero zero = zero := rfl
  rw [zz,Bool.xor_self] at h0
  have fail := congrArg f cancel
  rw [total,linear,linear,linear,linear,test ex0 row0,test ex1 row1,test ex2 row2,
    test ex3 row3,test ex4 row4,h0] at fail
  contradiction

#print axioms impossible
end NoSingleTest
