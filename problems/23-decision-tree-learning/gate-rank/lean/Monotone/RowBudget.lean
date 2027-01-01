import Monotone.FailureCover

/-! Numerical comparisons after removing the low obligations.
The two witnesses for the high problem can be different trees. -/
namespace CubeTree.RowBudget
open Finset

/-- Each vote is removed only once. Include the first part of a
final scan, and charge a singleton success to an enabled row. -/
theorem preliminary {D m₀ m t a c : ℚ} (pos : 1 ≤ D)
    (mm : 0 ≤ m) (aa : 0 ≤ a) (tt : 0 ≤ t)
    (rows : m₀ ≤ m+a+D*t) (vote : 128*D^3*c ≤ 2*D*(m₀+D*t)) :
    4*a+4*c-t ≤ 5*a+m := by
  have dp : 0 < D := by linarith
  have before : 64*D^2*c ≤ m₀+D*t := by
    apply le_of_mul_le_mul_left _ dp
    linarith
  have ds : D ≤ D^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right ds tt
  have h₂ := mul_le_mul_of_nonneg_right pos tt
  have h₃ := mul_le_mul_of_nonneg_right (pos.trans ds) (add_nonneg mm aa)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos dp)
  linarith

/-- The number of surviving rows is controlled by the zero transcript.
u counts short rows left by the pins on enabled inputs. -/
theorem pending {D p a u m l x : ℕ}
    (active : a ≤ D*x)
    (single : u ≤ (128*D^3 + D*p)*a)
    (pairs : l ≤ D*x)
    (minimal : m ≤ a+D*(u+D*(4*D^2+1)*l)) :
    m ≤ (D+D*((128*D^3+D*p)*D+D*(4*D^2+1)*D))*x := by
  have h := single.trans (Nat.mul_le_mul_left _ active)
  calc
    _ ≤ a+D*(u+D*(4*D^2+1)*l) := minimal
    _ ≤ D*x+D*((128*D^3+D*p)*(D*x)+D*(4*D^2+1)*(D*x)) :=
      Nat.add_le_add active (Nat.mul_le_mul_left _ (Nat.add_le_add h
        (Nat.mul_le_mul_left _ pairs)))
    _ = _ := by ring

structure Path where
  W : ℚ
  steps : ℚ

def room (r : ℚ) (y : Path) := r-y.W+y.steps

def works (s r K : ℚ) (y : Path) :=
  1 ≤ r-y.W ∧ 1 ≤ y.steps ∧ (2 ≤ r-y.W ∨ 2 ≤ y.steps) ∧
    K ≤ 16*s*y.W-4*s*y.steps

/-- Both extracted paths support the same program fee. Only the
larger reserve needs to pay for the sum of low charges. -/
theorem combine {s r C K z : ℚ} {y₁ y₂ : Path}
    (scale : 16*C ≤ s) (c : 1 ≤ C)
    (first : works s r K y₁) (second : works s r K y₂)
    (sum : z ≤ C*room r y₁+C*room r y₂) :
    K+z+4 ≤ GuardFee.target s r 0 := by
  have fit (y : Path) (ok : works s r K y) (h : z ≤ 2*C*room r y) :
      K+z+4 ≤ GuardFee.target s r 0 := by
    obtain ⟨q,k,e,b⟩ := ok
    have bound := GuardFee.many (s := s) (t := 2*C)
      (by linarith) (by linarith) q k e b h
    rwa [show y.W + (r-y.W) = r by ring] at bound
  rcases le_total (room r y₁) (room r y₂) with a|a
  · exact fit y₂ second (by linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ C by linarith)])
  exact fit y₁ first (by linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ C by linarith)])

/-- Limit the number of simultaneous controls even if an edge in
the formula also carries a complete inexpensive subprogram. -/
theorem count_small {I J : Type} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (B : Finset J) (raw : Finset I)
    (covers : J → Finset I) (p : ℕ)
    (todo : ∀ x ∈ A, x ∈ raw ∨ ∃ j ∈ B, x ∈ covers j)
    (cap : ∀ j ∈ B, (covers j).card ≤ p) :
    A.card ≤ raw.card + B.card*p := by
  have sub : A ⊆ raw ∪ B.biUnion covers := by
    intro x hx
    exact mem_union.mpr ((todo x hx).imp_right mem_biUnion.mpr)
  have b : (B.biUnion covers).card ≤ B.card*p := by
    calc
      _ ≤ ∑ j ∈ B, (covers j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ B, p := sum_le_sum cap
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left b _))

end CubeTree.RowBudget
