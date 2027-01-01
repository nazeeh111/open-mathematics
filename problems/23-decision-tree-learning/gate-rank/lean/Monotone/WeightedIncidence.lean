import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison by weighted incidence in a downward family. We work on
weights (the dual of counting by degree) so no subtraction of sets or
division by an incidence mass is needed. -/
namespace CubeTree.WeightedIncidence
open Finset
abbrev Weight := ℕ → ℚ
def Valid (w : Weight) : Prop := (∀ n, 0 ≤ w n) ∧ Monotone w
def up (w : Weight) : Weight := fun n => w (n+1)
def both (w : Weight) : Weight := fun n => w n + w (n+1)
variable {I J K L : Type}

/-- Other slots have total size t. The distinguished slot can either
be empty or be filled by one of q copies of any nonempty pattern. -/
def extend (D : Finset I) (len : I → ℕ) (t : ℕ) (q : ℚ) (w : Weight) : Weight :=
  fun n => w (n+t) + q * ∑ i ∈ D, w (n+t+len i)

theorem validExtend (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight)
    (ok : Valid w) : Valid (extend D len t 5 w) := by
  unfold Valid extend
  constructor
  · intro i
    exact add_nonneg (ok.1 _) (mul_nonneg (by decide) (sum_nonneg (fun _ _ => ok.1 _)))
  · intro a b h
    exact add_le_add (ok.2 (Nat.add_le_add_right h _))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        ok.2 (Nat.add_le_add_right (Nat.add_le_add_right h _) (len i))) (by decide))

theorem bothExtend (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight) :
    extend D len t 5 (both w) = both (extend D len t 5 w) := by
  funext n
  simp only [extend,both,sum_add_distrib,show n+1+t = n+t+1 by omega,
    show ∀ k, n+t+1+k = n+t+k+1 by intro k; omega]
  ring

/-- 7(1+5x) ≤ 6(1+6x) after averaging against w. One nonempty
choice contributes at least the mass of the empty choice. -/
theorem oneSlot (D : Finset I) (len : I → ℕ) (t : ℕ) (w : Weight)
    (ok : Valid w) (live : D.Nonempty) (n : ℕ) :
    7 * up (extend D len t 5 w) n ≤ 6 * extend D len t 6 (up w) n := by
  obtain ⟨a,ha⟩ := live
  have h : w (n+t+1) ≤ ∑ i ∈ D, w (n+t+len i+1) := by
    refine le_trans (ok.2 (show n+t+1 ≤ n+t+len a+1 by omega)) ?_
    exact single_le_sum (f := fun i => w (n+t+len i+1)) (fun i _ => ok.1 _) ha
  simp only [up,extend,show n+1+t = n+t+1 by omega,
    show ∀ k, n+t+1+k = n+t+k+1 by intro k; omega]
  linarith

/-- Reading the comparison against all nonnegative nondecreasing
weights also permits further products with arbitrary independent
families. The three ordinary slots are represented by B. -/
theorem layer (Z A Z' A' : Weight → ℚ)
    (D : Finset I) (len : I → ℕ) (B : Finset J) (size : J → ℕ)
    (live : D.Nonempty) (j : ℕ)
    (positive : ∀ u v, (∀ n, 7*u n ≤ 6*v n) → 7*Z u ≤ 6*Z v)
    (full : ∀ u, Z' u = ∑ a ∈ B, Z (extend D len (size a) 6 u))
    (part : ∀ u, Valid u → A' (both u) ≤
      ∑ a ∈ B, A (extend D len (size a) 5 (both u)))
    (prev : ∀ v, Valid v → 7^j*A (both v) ≤ 6^j*Z (up v))
    (w : Weight) (ok : Valid w) :
    7^(j+1)*A' (both w) ≤ 6^(j+1)*Z' (up w) := by
  rw [full]
  refine le_trans (mul_le_mul_of_nonneg_left (part w ok)
    (pow_nonneg (by decide : (0:ℚ) ≤ 7) _)) ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro a _
  rw [bothExtend]
  have x := prev _ (validExtend D len (size a) w ok)
  have y := positive _ _ (oneSlot D len (size a) w ok live)
  rw [pow_succ,pow_succ]
  linarith [mul_le_mul_of_nonneg_left y (pow_nonneg (by decide : (0:ℚ) ≤ 6) j)]

theorem average (B : Finset I) (size : I → ℕ) (u v : Weight)
    (le : ∀ n, 7*u n ≤ 6*v n) :
    7*(∑ i ∈ B, u (size i)) ≤ 6*(∑ i ∈ B, v (size i)) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => le _

/-- An explicit injection from losses times padding words to main
members times decoding tags also compares incidence when restricted
to the losses and main members containing a fixed control. -/
theorem padding (X : Finset I) (Y : Finset J) (P : Finset K) (T : Finset L)
    (a : I → ℚ) (b : J → ℚ) (f : I × K → J × L)
    (nonneg : ∀ j ∈ Y, 0 ≤ b j)
    (inside : ∀ p ∈ X ×ˢ P, f p ∈ Y ×ˢ T)
    (inj : Set.InjOn f (↑(X ×ˢ P) : Set (I × K)))
    (dominates : ∀ p ∈ X ×ˢ P, a p.1 ≤ b (f p).1) :
    (P.card : ℚ) * (∑ i ∈ X, a i) ≤ (T.card : ℚ) * (∑ j ∈ Y, b j) := by
  classical
  have h : (X ×ˢ P).image f ⊆ Y ×ˢ T := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact inside p hp
  calc
    _ = ∑ p ∈ X ×ˢ P, a p.1 := by simp [sum_product,nsmul_eq_mul,mul_sum]
    _ ≤ ∑ p ∈ X ×ˢ P, b (f p).1 := sum_le_sum dominates
    _ = ∑ q ∈ (X ×ˢ P).image f, b q.1 := by rw [sum_image inj]
    _ ≤ ∑ q ∈ Y ×ˢ T, b q.1 := by
      apply sum_le_sum_of_subset_of_nonneg h
      intro q hq _
      exact nonneg _ (mem_product.mp hq).1
    _ = _ := by simp [sum_product,nsmul_eq_mul,mul_sum]

end CubeTree.WeightedIncidence
