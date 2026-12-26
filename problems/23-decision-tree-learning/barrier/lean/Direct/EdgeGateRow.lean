import Direct.EdgeGateFourth
import Direct.EdgeGatePrice

/-! Column probabilities and support bounds imply a fourth moment. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

variable {I J : Type} (S : Finset J) (a w : J → ℕ)

/-- The column labels are reconstructed at each zero leaf. -/
theorem row_bound {n q : ℕ}
    (count : (S.filter (fun j => w j ≠ 0)).card ≤ 2^q)
    (small : ∀ j ∈ S, w j ≠ 0 → 2^q * (w j^4 * a j) ≤ n^4) :
    ∑ j ∈ S, w j^4 * a j ≤ n^4 := by
  let L := S.filter fun j => w j ≠ 0
  have h : ∑ j ∈ L, w j ^ 4 * a j = ∑ j ∈ S, w j ^ 4 * a j :=
    sum_filter_of_ne fun _ _ h => fun e => h (by rw [e]; simp)
  rw [← h]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < (2:ℕ) by decide) q)
  rw [Finset.mul_sum]
  have u : ∀ j ∈ L, 2^q * (w j^4 * a j) ≤ n^4 :=
    fun j hj => small j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  exact (sum_le_card_nsmul L _ _ u).trans (by
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ count)

/-- Integer fourth moment of the profile prices. The hypotheses
involve individual paths and supports of rows, never moments. -/
theorem moment (L : Finset I) (E : J → ℕ) (p : I → J → ℕ)
    (h z : I → ℕ) (B w : I → J → ℕ)
    {n v : ℕ} (pos : 0 < n) (many : L.card ≤ 4*v)
    (mass : ∀ j ∈ S, ∑ i ∈ L, p i j = n)
    (count : ∀ i ∈ L, (S.filter (fun j => p i j ≠ 0)).card ≤ 2^(h i + z i))
    (path : ∀ i ∈ L, ∀ j ∈ S, p i j ≠ 0 →
      charged (E j) (B i j) (h i) (w i j) ∧ p i j * B i j * 2^(w i j) ≤ n ∧
      z i ≤ w i j) :
    ∑ j ∈ S, 2^(E j / 128) ≤ (4*v)^4 := by
  refine le_trans (fourth L S p _ pos mass ?_) (Nat.pow_le_pow_left many _)
  intro i hi
  refine row_bound S _ (p i) (count i hi) ?_
  intro j hj hp
  obtain ⟨c,r,u⟩ := path i hi j hj hp
  exact dilute c r u

end Direct.GraphGate
