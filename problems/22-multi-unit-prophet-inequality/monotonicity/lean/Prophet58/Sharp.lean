import Prophet58.Staircase
import Prophet58.Origination

/-!
Sharpness is witnessed by ordinary positive-mean distributions. A
continuous minorant of each discretization converges off the single
beta-null point zero. The infimum over measures is evaluated before
any comparison of adjacent horizons.
-/

namespace Prophet58.Threshold
noncomputable section
open Set Filter Topology

variable {k m : ℕ}

namespace Maximizer
variable (A : Maximizer k m)

def minor (n : ℕ) (q : ℝ) :=
  min 1 (max 0 (((n:ℝ)+1)*q-1)) * A.f (max 0 (q-1/((n:ℝ)+1)))

theorem minor_cont (n : ℕ) : Continuous (A.minor n) := by
  have h := A.cont
  unfold minor
  fun_prop

theorem minor_range (n : ℕ) {q : ℝ} (hq : q ∈ unit) :
    |A.minor n q| ≤ A.f 1 := by
  have h : 0 ≤ A.f (max 0 (q-1/((n:ℝ)+1))) := A.nn.trans (A.mono (le_max_left _ _))
  rw [minor,abs_of_nonneg (mul_nonneg (le_min zero_le_one (le_max_left _ _)) h)]
  refine (mul_le_of_le_one_left h (min_le_left _ _)).trans (A.mono ?_)
  exact max_le zero_le_one ((sub_le_self _ (by positivity)).trans hq.2)

theorem minor_bound (n : ℕ) {q : ℝ} (hq : q ∈ unit) :
    A.minor n q ≤ integrated (A.sample n).law q := by
  have hd : 0 < (n:ℝ)+1 := by positivity
  by_cases hl : ((n:ℝ)+1)*q ≤ 1
  · rw [minor,max_eq_left (sub_nonpos.mpr hl),min_eq_right zero_le_one,zero_mul]
    exact (part_range _ _).1
  let r := ⌊((n:ℝ)+1)*q⌋₊
  have hr : 0 < r := Nat.floor_pos.mpr (not_le.mp hl).le
  have hr' : (r:ℝ) ≤ (n+1:ℝ)*q := Nat.floor_le (mul_nonneg hd.le hq.1)
  have hsize : r ≤ n+1 := by
    exact_mod_cast (hr'.trans (mul_le_of_le_one_right hd.le hq.2))
  have hu : q-1/(n+1:ℝ) ≤ (r:ℝ)/(n+1:ℝ) := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hd,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have he := (A.sample n).initial_segment (r := r) hsize (q := q)
    (by
      change (r:ℝ)/↑(n+1:ℕ) ≤ q
      rw [Nat.cast_succ,div_le_iff₀ hd,mul_comm]; exact hr')
  rw [sample_total,node,if_neg hr.ne'] at he
  have h0 := A.nn.trans (A.mono (le_max_left 0 (q-1/(n+1:ℝ))))
  exact le_trans (mul_le_of_le_one_left h0 (min_le_left _ _))
    ((A.mono (max_le (by positivity) hu)).trans he)

theorem minor_point {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => A.minor n q) atTop (𝓝 (A.f q)) := by
  have hn := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto (fun n : ℕ => max (0:ℝ) (q-1/(n+1:ℝ))) atTop (𝓝 q) := by
    simpa [max_eq_right hq.1.le] using
      (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := q)).sub hn)
  apply Tendsto.congr' _ ((A.cont.tendsto q).comp h)
  filter_upwards [hn.eventually (gt_mem_nhds (half_pos hq.1))] with n hu
  have v : 1 ≤ ((n:ℝ)+1)*q-1 := by
    have w : 1/((n:ℝ)+1) < q/2 := hu
    rw [div_lt_iff₀ (by positivity)] at w
    linarith
  simp [minor,min_eq_left (v.trans (le_max_right 0 _)),Function.comp_def]

theorem majorize (n : ℕ) :
    val (k+1) (k+m+2) * supply k m (A.minor n) ≤ 1 := by
  let L := (A.sample n).law
  have hv := (inv_pos.mpr A.fee_pos).le.trans (lower_inf k m A)
  have h := supply_mono k m (A.minor_cont n) (continuous_reward L)
    (fun _ hq => A.minor_bound n hq)
  rw [interchange] at h
  have u := (le_div_iff₀ (L.positive.trans_le (prophet_min L (k+m+1) k))).mp
    (val_upper L (k+m+1) k)
  exact (mul_le_mul_of_nonneg_left h hv).trans (u.trans (A.online_root n))

theorem sharp : val (k+1) (k+m+2) = (supply k m A.f)⁻¹ := by
  have h := supply_limit k m (B := A.f 1) A.minor_cont (fun n _ hq => A.minor_range n hq)
    (fun _ hq => A.minor_point hq)
  have e := le_of_tendsto' (h.const_mul (val (k+1) (k+m+2))) A.majorize
  refine le_antisymm ?_ (lower_inf k m A)
  rw [← one_div,le_div_iff₀ A.fee_pos]
  exact e

end Maximizer

theorem calibrated (k m : ℕ) :
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ J, Schedule p (k+1) (m+1) J ∧
    ∀ f, Continuous f → J f = val (k+1) (k+m+2) * supply k m f := by
  obtain ⟨A⟩ := maximizer k m
  obtain ⟨hp,J,s,e⟩ := labels_exist A
  exact ⟨A.p,⟨A.pos,hp⟩,J,s,by rw [A.sharp]; exact e⟩

theorem pooled_schedule (k m : ℕ) :
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ J, Schedule p (k+1) (m+2) J ∧
      Pooled k m (val (k+1) (k+m+3)) J := by
  obtain ⟨p,hp,J,s,e⟩ := calibrated k (m+1)
  refine ⟨p,hp,J,s,?_⟩
  intro f cf
  rw [e f cf,supplied,show k+(m+1)+2=k+m+3 by omega]

end
end Prophet58.Threshold
