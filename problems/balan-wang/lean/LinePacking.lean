import LineOrder
import Mathlib.Data.Real.Sqrt

/-! A packing estimate on the chart and the scalar step in the lower bound. -/
noncomputable section
namespace CriticalFrames.Line
open Finset
variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {s : ι → ℝ} {i j : ι}


def space (T : Finset ι) (s : ι → ℝ) (i : ι) :=
  if h : T.Nonempty then T.inf' h (fun j => if i = j then (1:ℝ)/2 else |s j - s i|) else 0

theorem space_spec (hs : Chart T s) (hi : i ∈ T) :
    0 < space T s i ∧ space T s i ≤ 1/2 ∧
    (∀ j ∈ T, i ≠ j → space T s i ≤ |s j - s i|) ∧
    (space T s i < 1/2 → ∃ j ∈ T, i ≠ j ∧ space T s i = |s j - s i|) := by
  have hn : T.Nonempty := ⟨i,hi⟩
  rw [space,dif_pos hn]
  let f j := if i = j then (1:ℝ)/2 else |s j - s i|
  obtain ⟨j,hj,e⟩ := T.exists_mem_eq_inf' hn f
  refine ⟨?_,?_,?_,?_⟩
  · change 0 < T.inf' hn f
    rw [e]
    unfold f
    split
    · norm_num
    next h =>
      exact abs_pos.mpr (sub_ne_zero.mpr (fun he => h (hs.inj _ hi _ hj he.symm)))
  · exact (Finset.inf'_le f hi).trans (by simp [f])
  · intro k hk hne
    exact (Finset.inf'_le f hk).trans (by simp [f,hne])
  · intro h
    have ne : i ≠ j := by
      intro e'
      have q : T.inf' hn f = 1/2 := e.trans (if_pos e')
      exact h.ne q
    exact ⟨j,hj,ne,e.trans (if_neg ne)⟩

theorem space_sum (hs : Chart T s) : ∑ i ∈ T, space T s i ≤ 5 := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · norm_num
  obtain ⟨r,hr,hm⟩ := T.exists_max_image s hn
  have e : (∑ i ∈ T.erase r, space T s i) ≤ ∑ i ∈ T, gap T s i := by
    refine le_trans (b := ∑ i ∈ T.erase r, gap T s i) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => gap_nonneg _ _ _))
    intro i hi
    have hi' := mem_of_mem_erase hi
    have hlt := last_cut hs hr hm hi' (mem_erase.mp hi).1
    have hj := step_spec hr hlt
    have he : i ≠ step T s i := fun h => hj.2.1.ne (congrArg s h)
    have p := (space_spec hs hi').2.2.1 _ hj.1 he
    rw [abs_of_pos (sub_pos.mpr hj.2.1)] at p
    exact p
  rw [← sum_erase_add _ _ hr]
  linarith only [e,gap_sum hs,(space_spec hs hr).2.1]

theorem tangent_bound {d N y : ℝ} (hd : 0 < d) (hn : 40 ≤ N) (hy : 0 ≤ y)
    (he : d < 1/2 → 1 ≤ 2*d*y) :
    √N * (20-N*d) ≤ 200 * (√d * y) := by
  have hp := Real.sqrt_pos_of_pos hd
  have hN := Real.sqrt_nonneg N
  have hd' := Real.sq_sqrt hd.le
  have hN' := Real.sq_sqrt (show 0 ≤ N by linarith)
  by_cases h : 20 ≤ N*d
  · have p := mul_nonpos_of_nonneg_of_nonpos hN (sub_nonpos.mpr h)
    exact p.trans (mul_nonneg (by norm_num) (mul_nonneg hp.le hy))
  have dsmall : d < 1/2 := by
    by_contra! he'
    nlinarith
  have huv : (√N * √d)^2 ≤ 20 := by rw [mul_pow,hN',hd']; exact (not_le.mp h).le
  have small : √N * √d ≤ 5 := by nlinarith
  have b : √N * √d * (20-N*d) ≤ 100 := by
    have hz : 0 ≤ N*d := mul_nonneg (by linarith) hd.le
    nlinarith [mul_nonneg (mul_nonneg hN hp.le) hz]
  apply le_of_mul_le_mul_left _ hp
  have r : √d * (200 * (√d*y)) = 200*d*y := by
    calc
      _ = 200 * (√d)^2 * y := by ring
      _ = _ := by rw [hd']
  rw [r]
  linarith only [b,he dsmall]

theorem angular {G : Finset ι} {N : ℝ} (hs : Chart T s) (hG : G ⊆ T)
    (hn : 40 ≤ N) (hsize : N ≤ 2*G.card) (y : ι → ℝ)
    (hy : ∀ i ∈ G, 0 ≤ y i) (he : ∀ i ∈ G, space T s i < 1/2 → 1 ≤ 2*space T s i*y i) :
    N * √N / 40 ≤ ∑ i ∈ G, √(space T s i) * y i := by
  have e := sum_le_sum (s := G) (fun i hi =>
    tangent_bound (space_spec hs (hG hi)).1 hn (hy i hi) (he i hi))
  have g : (∑ i ∈ G, space T s i) ≤ 5 :=
    (sum_le_sum_of_subset_of_nonneg hG (fun _ ht _ => (space_spec hs ht).1.le)).trans
      (space_sum hs)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at e
  have h := Real.sqrt_nonneg N
  have p := mul_le_mul_of_nonneg_left g (show 0 ≤ N by linarith)
  have b := mul_le_mul_of_nonneg_left (show 5*N ≤ G.card*20 - N*(∑ i ∈ G, space T s i)
    by linarith only [p,hsize]) h
  linarith only [e,b]

end CriticalFrames.Line
end
