import IncidenceArray
import LocalEstimate
import VolumeRatio

/-! Transfer from individual two-dimensional quotients to a bound on
the squared least singular values of all square row submatrices. -/
noncomputable section
namespace CriticalFrames.Geometry
open Finset
variable {n m : ℕ} {a : ArrayR n m} {t : ℝ} {S : Sites n} {i j : Fin n}
variable {H : Sites n} {u v : Vec m}


def volume (a : ArrayR n m) (S : Sites n) := √(wt a S)

theorem Stable.vol_sq (h : Stable a t) (hc : H.card ≤ m) :
    volume a H ^ 2 = wt a H := Real.sq_sqrt (h.weight_pos hc).le

theorem Stable.vol_step (h : Stable a t) (hc : H.card < m) (hi : i ∉ H) :
    volume a (insert i H) = volume a H * √(sq (pr a H (a i))) := by
  unfold volume
  rw [h.volume_insert hc hi,Real.sqrt_mul (h.weight_pos hc.le).le]

theorem Stable.vol_sum (h : Stable a t) {k : ℕ} (hk : k ≤ m) :
    ∑ H ∈ level n k, volume a H ^ 2 = mass a k :=
  sum_congr rfl (fun _ hh => h.vol_sq ((in_level.mp hh).trans_le hk))

theorem Stable.one_row (h : Stable a t) {k : ℕ} (hk : k+2 = m) (hH : H.card = k)
    {N : ℝ} (hN : N = ↑(n-k)) (hlarge : 40 ≤ N) :
    ∃ w : Sites n → ℝ,
      (N * √N / 40) * volume a H ^ 2 ≤
          ∑ J ∈ level n (k+1), volume a J * (w J * column a H J) ∧
      (∑ J ∈ level n (k+1), w J ^ 2 * ∑ R ∈ level n k, column a R J ^ 2) ≤
          1000000 * t⁻¹ * volume a H ^ 2 := by
  have hc : H.card + 2 = m := by omega
  obtain ⟨u,v,b,hs⟩ := h.orientation hc
  let G := windowSet a H u v 1
  let d := distance a H u v
  have bd : N ≤ 2 * (G.card : ℝ) := by
    rw [card_compl,Fintype.card_fin,hH] at hs
    rw [hN]
    exact_mod_cast hs
  let g := fun i => √(d i) * volume a H
  let add := fun i => insert i H
  have hc' (i) (hi : i ∈ G) : (add i).card = k+1 := by
    rw [show add i = insert i H from rfl,card_insert_of_not_mem (window_ok hi).1,hH]
  have mem (i) (hi : i ∈ G) : add i ∈ level n (k+1) := in_level.mpr (hc' i hi)
  have p : Set.InjOn add ↑G := insert_inj _ _ _ _
  refine ⟨place G add g,?_,?_⟩
  · rw [place_sum p mem g (fun J x => volume a J * (x * column a H J)) (by simp)]
    have e := mul_le_mul_of_nonneg_right (h.packing hc b hlarge bd) (sq_nonneg (volume a H))
    refine e.trans (le_of_eq ?_)
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have hn := (window_ok hi).1
    unfold add g d
    rw [h.vol_step (by omega) hn,column_add a hn]
    ring
  · rw [place_sum p mem g (fun J x => x ^ 2 * ∑ R ∈ level n k, column a R J ^ 2) (by simp)]
    have e := mul_le_mul_of_nonneg_right (h.lift hc b) (sq_nonneg (volume a H))
    refine le_trans (le_of_eq ?_) e
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he : 0 ≤ d i := (Line.space_spec (h.chart hc b (le_refl (2:ℝ))).1
      (window_sub _ _ _ _ (by norm_num : (1:ℝ) ≤ 2) hi)).1.le
    rw [column_sq a (hc' i hi)]
    unfold g
    rw [mul_pow,Real.sq_sqrt he]
    unfold d add total
    ring

theorem Stable.global_energy (h : Stable a t) {k : ℕ} (hk : k+2 = m)
    {N : ℝ} (hN : N = ↑(n-k)) (hn : 40 ≤ N) :
    N^3 * mass a k ≤ 1600000000 * t⁻¹ * mass a (k+1) := by
  classical
  have ex (H : Sites n) : ∃ w : Sites n → ℝ,
      H ∈ level n k →
      (N * √N / 40) * volume a H ^ 2 ≤
          ∑ J ∈ level n (k+1), volume a J * (w J * column a H J) ∧
      (∑ J ∈ level n (k+1), w J ^ 2 * ∑ R ∈ level n k, column a R J ^ 2) ≤
          1000000 * t⁻¹ * volume a H ^ 2 := by
    by_cases hh : H ∈ level n k
    · obtain ⟨w,hw⟩ := h.one_row hk (in_level.mp hh) hN hn
      exact ⟨w,fun _ => hw⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hh h)⟩
  choose f hf using ex
  have hv : 0 < ∑ H ∈ level n k, volume a H ^ 2 := by
    rw [h.vol_sum (by omega)]
    exact h.mass_pos (by omega)
  have he : 0 ≤ N * √N / 40 :=
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
  have hx := CriticalFrames.transfer (level n k) (level n (k+1)) (volume a) (volume a)
    f (column a) (N * √N / 40) 1000000 (√(t⁻¹)) hv he
    (fun H hH => (hf H hH).1)
    (fun H hH => by rw [Real.sq_sqrt (inv_nonneg.mpr h.pos.le)]; exact (hf H hH).2)
  rw [h.vol_sum (show k ≤ m by omega),h.vol_sum (show k+1 ≤ m by omega),
    Real.sq_sqrt (inv_nonneg.mpr h.pos.le),div_pow,mul_pow,Real.sq_sqrt (by linarith)] at hx
  linarith only [hx]

end CriticalFrames.Geometry
end
