import Direct.TollTotal
import Direct.TollSpend

/-! Defer one position. Its directional product pays for the initial weight on the remaining inputs. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I} {k : ℕ}

theorem powers_nine {A : Type} (s : Finset A) (w : A → ℕ) :
    (∑ x ∈ s, (w x)^9) ≤ (∑ x ∈ s, w x)^9 := by
  let a := ∑ x ∈ s, w x
  have h : (∑ x ∈ s, (w x)^9) ≤ ∑ x ∈ s, a^8 * w x := by
    apply sum_le_sum
    intro j p
    have one : w j ≤ a := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) p
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left one _)
  rw [← mul_sum] at h
  exact h

omit [Fintype J] in
theorem fee_terms {a p : J → ℕ} (fees : ∀ i, 2^(a i) ≤ p i ^ 9) (C : Finset J) :
    weight a C ≤ amount p C ^ 9 := by
  rw [weight,amount,← prod_pow_eq_pow_sum,← prod_pow]
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i A no ih =>
    rw [prod_insert no,prod_insert no]
    exact Nat.mul_le_mul (fees i) ih

theorem Frame.ninth (d : Frame S g q f k) {a : J → ℕ}
    (fees : ∀ i, 2^(a i) ≤ U false (g i)^9) :
    total q ∅ a ≤ (2*k*V f)^9 := by
  have h : (∑ C ∈ zeros q, weight a C) ≤ budget q (costs g)^9 := by
    apply le_trans _ (powers_nine (zeros q) (amount (costs g)))
    exact sum_le_sum fun C _ => fee_terms fees C
  have sub : pools q ∅ ⊆ zeros q := filter_subset _ _
  exact (sum_le_sum_of_subset sub).trans (h.trans (Nat.pow_le_pow_left d.weighted _))

def stratum (q : Fb J) (i : J) (Y : Finset J) :=
  (pools q Y).filter (fun N => i ∈ N)

def reserve (q : Fb J) (i : J) (Y : Finset J) (a : J → ℕ) :=
  ∑ N ∈ stratum q i Y, weight a N

omit [Fintype J] in
theorem head_term {i : J} {a p : J → ℕ} (off : a i = 0) (pos : 1 ≤ p i)
    (fees : ∀ j, j ≠ i → 2^(a j) ≤ p j ^ 9) (C : Finset J) (hit : i ∈ C) :
    weight a C * p i^9 ≤ amount p C ^ 9 := by
  have u : ∀ j, 2^(a j) ≤ p j ^ 9 := by
    intro j
    by_cases eq : j = i
    · rw [eq,off,pow_zero]
      exact pos.trans (Nat.le_self_pow (by decide) _)
    exact fees _ eq
  have low := fee_terms u (C.erase i)
  have eq : weight a C = weight a (C.erase i) := by
    rw [weight,weight,← add_sum_erase C a hit,off,Nat.zero_add]
  rw [eq,amount,← prod_erase_mul _ _ hit,Nat.mul_pow]
  exact Nat.mul_le_mul_right _ low

theorem Frame.preferred (d : Frame S g q f k) {a : J → ℕ} (i : J) (off : a i = 0)
    (fees : ∀ j, j ≠ i → 2^(a j) ≤ U false (g j)^9) :
    reserve q i ∅ a * V (g i)^9 ≤ (2*k*V f)^9 := by
  let L := stratum q i ∅
  have s : L ⊆ zeros q := fun N h => (mem_filter.mp (mem_filter.mp h).1).1
  have v : V (g i) ≤ costs g i := V_le_U _ _
  have pos : 1 ≤ costs g i := (V_positive (d.on i)).trans v
  rw [reserve,sum_mul]
  apply le_trans _ (Nat.pow_le_pow_left d.weighted 9)
  apply le_trans _ (powers_nine (zeros q) (amount (costs g)))
  apply le_trans _ (sum_le_sum_of_subset s)
  apply sum_le_sum
  intro C h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 9)).trans
    (head_term off pos fees C (mem_filter.mp h).2)

end Direct.Toll
