import Secants

/-! A dimension-free vector version of the estimate for divided differences. -/
noncomputable section
namespace CriticalFrames.Line
open Finset
variable {ι : Type*} {T : Finset ι} {s : ι → ℝ} {i j : ι}

variable {κ : Type*} {K : Finset κ} {d : ι → ℝ} {L : ℝ} {f : ι → κ → ℝ}

def Lip (T : Finset ι) (s : ι → ℝ) (K : Finset κ) (L : ℝ) (f : ι → κ → ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, (∑ k ∈ K, (f j k - f i k)^2) ≤ (s j - s i)^2 * L

theorem Lip.neg (h : Lip T s K L f) : Lip T (fun i => -s i) K L f := by
  intro i hi j hj
  dsimp
  rw [neg_sub_neg,sub_sq_comm]
  exact h i hi j hj

def right (T : Finset ι) (s : ι → ℝ) (f : ι → κ → ℝ) (i : ι) (k : κ) :=
  forward T s (fun j => f j k) i

def dev (T : Finset ι) (s : ι → ℝ) (f : ι → κ → ℝ) (i : ι) (k : κ) :=
  max (right T s f i k) (right T (fun j => -s j) f i k)

theorem dev_nn (s : ι → ℝ) (f : ι → κ → ℝ) (hi : i ∈ T) (k : κ) :
    0 ≤ dev T s f i k :=
  (forward_nonneg s (fun j => f j k) hi).trans (le_max_left _ _)

theorem dev_bound (hs : Chart T s) (f : ι → κ → ℝ) (hi : i ∈ T) (hj : j ∈ T)
    (hn : i ≠ j) (k : κ) :
    |f j k - f i k| / |s j - s i| ≤ dev T s f i k := by
  rcases lt_or_gt_of_ne (show s i ≠ s j from fun e => hn (hs.inj i hi j hj e)) with h | h
  · obtain ⟨_,_,_,b⟩ := forward_witness s (fun j => f j k) hi
    have e := b j hj
    rw [secant,if_pos h] at e
    rw [abs_of_pos (sub_pos.mpr h)]
    exact e.trans (le_max_left _ _)
  · obtain ⟨_,_,_,b⟩ := forward_witness (fun j => -s j) (fun j => f j k) hi
    have e := b j hj
    simp only [secant,if_pos (neg_lt_neg h),neg_sub_neg] at e
    rw [abs_sub_comm (s j),abs_of_pos (sub_pos.mpr h)]
    exact e.trans (le_max_right _ _)

theorem right_energy (hs : Chart T s) (hd : Separated T s d) (hl : 0 ≤ L)
    (hf : Lip T s K L f) :
    (∑ i ∈ T, d i * ∑ k ∈ K, (right T s f i k)^2) ≤ 16 * L := by
  have p := sum_le_sum (s := K) (fun k _ => forward_energy hs (fun i => f i k) hd)
  rw [sum_comm,← mul_sum, sum_comm (s := K)] at p
  simp_rw [← mul_sum] at p
  refine p.trans ?_
  have e (i) (hi : i ∈ T) : (∑ k ∈ K, (f (step T s i) k - f i k)^2 / gap T s i) ≤
        gap T s i * L := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    have hp := gap_nonneg T s i
    rcases hp.eq_or_lt with h | h
    · rw [← h,div_zero,zero_mul]
    rw [div_le_iff₀ h]
    refine (hf i hi _ (step_mem s hi)).trans (le_of_eq ?_)
    unfold gap
    ring
  have he := sum_le_sum e
  rw [← sum_mul] at he
  have heu := he.trans (mul_le_mul_of_nonneg_right (gap_sum hs) hl)
  linarith only [heu]

theorem dev_energy (hs : Chart T s) (hd : Separated T s d) (hl : 0 ≤ L)
    (hf : Lip T s K L f) :
    (∑ i ∈ T, d i * ∑ k ∈ K, (dev T s f i k)^2) ≤ 32 * L := by
  have e := add_le_add (right_energy hs hd hl hf) (right_energy hs.neg hd.neg hl hf.neg)
  rw [← sum_add_distrib] at e
  refine le_trans (sum_le_sum ?_) (e.trans (le_of_eq (by ring)))
  intro i hi
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hd i hi).1
  apply sum_le_sum
  intro k _
  unfold dev
  rcases le_total (right T s f i k) (right T (fun j => -s j) f i k) with p | p
  · rw [max_eq_right p]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left p]; exact le_add_of_nonneg_right (sq_nonneg _)

end CriticalFrames.Line
end
