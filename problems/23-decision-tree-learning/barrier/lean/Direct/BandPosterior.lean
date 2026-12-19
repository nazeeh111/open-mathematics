import Direct.BandDisclosure
import Direct.BandMixing

/-! From observations of a random input to a tail bound on conditional activation. This counts histories at one depth or one stopping time. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

namespace Conditional

variable {I J : Type} [Fintype I]

/-- A finite posterior counting bound. On every bad history the mean
count is at least twice the threshold, and the count is bounded by M.
Histories form a partition, regardless of the observation policy. -/
theorem rare (A : I → ℕ) {M k : ℕ} (bounded : ∀ i, A i ≤ M)
    [DecidableEq J] (v : I → J) (bad : J → Prop)
    (high : ∀ j ∈ univ.image v, bad j →
      2*k*(univ.filter fun i => v i = j).card ≤
        ∑ i ∈ univ.filter (fun i => v i = j), A i) :
    k*(univ.filter fun i => bad (v i)).card ≤
      M*(univ.filter fun i => k ≤ A i).card := by
  let W := (univ.image v).filter bad
  let C (j : J) := univ.filter fun x => v x = j
  have part (f : I → ℕ) : ∑ j ∈ W, ∑ i ∈ C j, f i =
      ∑ i, if bad (v i) then f i else 0 := by
    simp only [C,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have mem : v i ∈ univ.image v := mem_image_of_mem v (mem_univ i)
    simp [W,mem]
  have sh (j : J) (h : j ∈ W) : 2*k*(C j).card ≤ ∑ i ∈ C j, A i :=
    high j (mem_filter.mp h).1 (mem_filter.mp h).2
  have m := sum_le_sum sh
  have total : ∑ j ∈ W, (C j).card = (univ.filter fun i => bad (v i)).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_filter] using part (fun _ => 1)
  rw [← mul_sum,total,part] at m
  have indiv (i : I) : (if bad (v i) then A i else 0) ≤
      k*(if bad (v i) then 1 else 0) + M*(if k ≤ A i then 1 else 0) := by
    have b := bounded i
    split_ifs <;> omega
  have up := sum_le_sum (s := univ) (fun i _ => indiv i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter] at up
  linarith only [m,up]

omit [Fintype I] in
/-- The conditional probability of a single active word is bounded
below by the probability of no activity times the sum of the word
probabilities. No division by zero is needed. -/
theorem single (S : Finset I) (p : I → ℚ)
    (hp : ∀ i ∈ S, p i ∈ Set.Icc (0:ℚ) 1) [DecidableEq I] :
    (∏ i ∈ S, (1-p i)) * ∑ i ∈ S, p i ≤
      ∑ i ∈ S, (p i * ∏ j ∈ S.erase i, (1-p j)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have aux (W : Finset I) (m : W ⊆ S) : 0 ≤ ∏ j ∈ W, (1-p j) := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert j W hj ih =>
      rw [prod_insert hj]
      exact mul_nonneg (sub_nonneg.mpr (hp _ (m (mem_insert_self _ _))).2)
        (ih ((subset_insert _ _).trans m))
  have d := aux _ (erase_subset i S)
  rw [mul_comm _ (p i),← mul_prod_erase S (fun j => 1-p j) hi]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left d (sub_le_self _ (hp _ hi).1)) (hp _ hi).1

/-- If at least half the recorded labels must land in the selected
child, at most two child names can have that property. -/
theorem few_children [Fintype J] [DecidableEq J] (a : I → J)
    (nonempty : 0 < Fintype.card I) :
    (univ.filter fun j => Fintype.card I ≤ 2*(univ.filter fun i => a i = j).card).card ≤ 2 := by
  let A := univ.filter fun j => Fintype.card I ≤ 2*(univ.filter fun i => a i = j).card
  let m (j : J) := (univ.filter fun i => a i = j).card
  have add : ∑ j, m j = Fintype.card I := by
    simp only [m,card_filter]
    rw [sum_comm]
    simp
  have le : A.card * Fintype.card I ≤ 2*∑ j ∈ A, m j := by
    rw [mul_sum]
    have each (j : J) (h : j ∈ A) : Fintype.card I ≤ 2*m j := (mem_filter.mp h).2
    simpa using sum_le_sum each
  have h : ∑ j ∈ A, m j ≤ Fintype.card I := (sum_le_sum_of_subset (subset_univ A)).trans add.le
  exact Nat.le_of_mul_le_mul_right (le.trans (Nat.mul_le_mul_left _ h)) nonempty

theorem overlap [Fintype J] [DecidableEq J] (a : I → J)
    (nonempty : 0 < Fintype.card I) (p : Mixing.Law J) (h : Mixing.low p) :
    (Fintype.card J : ℚ) * ∑ j ∈ univ.filter
      (fun j => Fintype.card I ≤ 2*(univ.filter fun i => a i = j).card), p.mass j ≤ 4 := by
  let A := univ.filter fun j => Fintype.card I ≤ 2*(univ.filter fun i => a i = j).card
  rw [mul_sum]
  have q : (A.card : ℚ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 from few_children a nonempty)
  refine (sum_le_sum (s := A) fun i _ => h i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith

end Conditional

end Direct.Band
