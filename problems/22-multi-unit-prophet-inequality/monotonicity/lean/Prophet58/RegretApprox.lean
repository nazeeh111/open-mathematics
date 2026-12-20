import Prophet58.RegretSamples

/-! Convergence for the prophet objective, with no relaxation of the support bound. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold

open Filter Topology

namespace Profile
variable (A : Profile)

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


theorem bound (k m : ℕ) {s : ℝ} (hs : s ∈ unit) :
    s*supply k m A.f ≤ matrix A.f k (m+1) + value (k+1) (k+m+2) s := by
  have h := supply_limit k m (B := A.f 1) A.minor_cont (fun n _ hq => A.minor_range n hq)
    (fun _ hq => A.minor_point hq)
  apply le_of_tendsto' (h.const_mul s)
  intro n
  have p := supply_mono k m (A.minor_cont n) (continuous_reward (A.sample n).law)
    (fun _ hq => A.minor_bound n hq)
  rw [interchange] at p
  have r := test (k+1) (k+m+2) hs (A.sample_bounded n)
  rw [matrix,show k+1+(m+1) = k+m+2 by omega]
  linarith only [r,A.online_upper n (k+m+2) (k+1),mul_le_mul_of_nonneg_left p hs.1]

end Profile

end
end Prophet58.Regret
