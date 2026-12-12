import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Fixed-point operations in the short-horizon checker. This file proves
the split product and the power enclosure for arbitrary parenthesizations.
The natural-number model does not include machine overflow.
-/

namespace Prophet58.Rounding

def mul (W x y : ℕ) :=
  let a := x / W
  let b := y / W
  let c := x % W
  let d := y % W
  a*b + (a*d + b*c + c*d/W)/W

theorem limbs {W : ℕ} (hw : 0 < W) (x y : ℕ) : mul W x y = x*y/(W*W) := by
  have h : ∀ a b c d : ℕ, (a*W+c)*(b*W+d)/(W*W) =
      a*b + (a*d+b*c+c*d/W)/W := by
    intro a b c d
    rw [← Nat.div_div_eq_div_mul]
    rw [show (a*W+c)*(b*W+d) = c*d + (a*d+b*c+(a*b)*W)*W by ring]
    rw [Nat.add_mul_div_right _ _ hw]
    rw [show c*d/W + (a*d+b*c+a*b*W) = a*d+b*c+c*d/W+a*b*W by omega]
    rw [Nat.add_mul_div_right _ _ hw, Nat.add_comm]
  have hh := h (x/W) (y/W) (x%W) (y%W)
  rw [Nat.mul_comm (x/W), Nat.mul_comm (y/W), Nat.div_add_mod, Nat.div_add_mod] at hh
  exact hh.symm

noncomputable def value (D x : ℕ) : ℝ := (x:ℝ) / (D:ℝ)

theorem mul_bounds {D : ℕ} (hd : 0 < D) (x y : ℕ) :
    value D (x*y/D) ≤ value D x * value D y ∧
    value D x * value D y ≤ value D (x*y/D) + 1 / (D:ℝ) := by
  have h : (0:ℝ) < D := by exact_mod_cast hd
  have lo : ((x*y/D:ℕ):ℝ)*D ≤ (x:ℝ)*y := by
    exact_mod_cast Nat.div_mul_le_self (x*y) D
  have hi : (x:ℝ)*y < (((x*y/D:ℕ):ℝ)+1)*D := by
    have h1 : x*y < (x*y/D+1)*D := by
      have h2 := Nat.mod_add_div (x*y) D
      have h3 := Nat.mod_lt (x*y) hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x*y/D)]
      omega
    exact_mod_cast h1
  unfold value
  constructor
  · rw [div_mul_div_comm, le_div_iff₀ (mul_pos h h), ← mul_assoc,
      div_mul_cancel₀ _ h.ne']
    exact lo
  · rw [div_mul_div_comm, ← add_div, div_le_iff₀ (mul_pos h h), ← mul_assoc,
      div_mul_cancel₀ _ h.ne']
    exact hi.le

inductive Product where
  | atom
  | node (l r : Product)

def Product.size : Product → ℕ
  | .atom => 1
  | .node l r => l.size + r.size

def Product.raw (D x : ℕ) : Product → ℕ
  | .atom => x
  | .node l r => l.raw D x * r.raw D x / D

theorem Product.bounds (t : Product) {D x : ℕ} (hd : 0 < D) (hx : x ≤ D) :
    let p := value D x ^ t.size
    let a := value D (t.raw D x)
    0 ≤ a ∧ a ≤ p ∧ p ≤ 1 ∧ p ≤ a + ((t.size:ℝ)-1)/D := by
  have h : (0:ℝ) < D := by exact_mod_cast hd
  induction t with
  | atom =>
    simp only [size,raw,pow_one,Nat.cast_one,sub_self,zero_div,add_zero]
    have h₁ : value D x ≤ 1 := (div_le_one h).mpr (by exact_mod_cast hx)
    exact ⟨div_nonneg (Nat.cast_nonneg _) h.le, le_rfl, h₁, le_rfl⟩
  | node l r il ir =>
    dsimp only at il ir
    obtain ⟨hl0,hl1,hl2,hl3⟩ := il
    obtain ⟨hr0,hr1,hr2,hr3⟩ := ir
    obtain ⟨hlo,hhi⟩ := mul_bounds hd (l.raw D x) (r.raw D x)
    simp only [size,raw,Nat.cast_add,pow_add]
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.le, hlo.trans ?_, ?_, ?_⟩
    · exact mul_le_mul hl1 hr1 hr0 (hl0.trans hl1)
    · exact mul_le_one₀ hl2 (hr0.trans hr1) hr2
    · have a := mul_le_mul_of_nonneg_left hr2 (sub_nonneg.mpr hl1)
      have b := mul_le_mul_of_nonneg_right (hl1.trans hl2) (sub_nonneg.mpr hr1)
      have e : ((l.size:ℝ)+r.size-1)/D =
          ((l.size:ℝ)-1)/D + ((r.size:ℝ)-1)/D + 1/D := by ring
      rw [e]
      linarith only [a,b,hhi,hl3,hr3]

#print axioms limbs
#print axioms mul_bounds
#print axioms Product.bounds
end Prophet58.Rounding

