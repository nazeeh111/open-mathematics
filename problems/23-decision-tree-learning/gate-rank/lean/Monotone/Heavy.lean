import Monotone.Ranked
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Selection at a multiplicative threshold. D is the set read on
a completed path. A possible support S need not be known to us. -/
namespace CubeTree.Survey
open Finset Reserve
variable {I : Type}

def high (w : I → ℕ) (D : Finset I) (q : ℕ) :=
  D.filter fun i => 2^q < w i

theorem cost_pos (w : I → ℕ) (pos : ∀ i, 0 < w i) (S : Finset I) :
    0 < cost w S := by
  show 1 ≤ cost w S
  simpa [cost] using ordered_cost S (fun _ => 1) w pos

variable [DecidableEq I]

theorem inside (w : I → ℕ) (pos : ∀ i, 0 < w i)
    (S D : Finset I) (q v : ℕ) (hit : S ⊆ D)
    (budget : cost w D ≤ v) (big : v ≤ 2^q * cost w S) :
    high w D q ⊆ S := by
  intro i hi
  obtain ⟨seen,heavy⟩ := mem_filter.mp hi
  by_contra missing
  have h : w i * cost w S ≤ cost w D := by
    rw [show w i * cost w S = cost w (insert i S) from (prod_insert missing).symm]
    exact Ranked.subset_cost w pos (insert_subset_iff.mpr ⟨seen,hit⟩)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right heavy (cost_pos w pos S)))
    (h.trans (budget.trans big))

theorem keep_weight (w : I → ℕ) (pos : ∀ i, 0 < w i)
    (S D : Finset I) (q v r : ℕ) (hit : S ⊆ D)
    (budget : cost w D ≤ v) (big : v ≤ 2^q * cost w S) (few : S.card ≤ r) :
    v ≤ 2^((r+1)*q) * cost w (high w D q) := by
  have h := inside w pos S D q v hit budget big
  let H := high w D q
  have little (i : I) (hi : i ∈ S \ H) : w i ≤ 2^q := by
    obtain ⟨si,miss⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun gt => miss (mem_filter.mpr ⟨hit si,gt⟩))
  have bound : cost w (S \ H) ≤ (2^q)^r := by
    refine le_trans ?_ (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
      ((card_le_card (show S \ H ⊆ S from sdiff_subset)).trans few))
    unfold cost
    exact (prod_le_prod (fun _ _ => Nat.zero_le _) little).trans_eq (by simp)
  have decomp : cost w (S \ H) * cost w H = cost w S := prod_sdiff h
  apply big.trans
  rw [← decomp]
  calc
    _ ≤ 2^q * ((2^q)^r * cost w H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by
      rw [← Nat.mul_assoc, ← pow_succ', ← pow_mul, Nat.mul_comm q (r+1)]

theorem finishes {m q p v : ℕ} (pos : 0 < p) (big : v ≤ 2^q * p)
    (path : 2^m * p ≤ 2*v) : m < q+2 := by
  by_contra h
  have lo : 2^(q+2) * p ≤ 2*v :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans path
  rw [pow_add] at lo
  have : 2^q * 2^2 * p = 4 * (2^q * p) := by ring
  rw [this] at lo
  have x : 0 < 2^q * p := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  omega

end CubeTree.Survey
