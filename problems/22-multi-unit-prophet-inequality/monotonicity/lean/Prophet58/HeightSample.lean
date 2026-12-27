import Prophet58.Sharp
import Mathlib.Tactic.LinearCombination

/-! Approximation with a fixed cap. Equal masses sample a clipped integrated
quantile. We adapt the staircase proof to enforce a bound at every atom. -/
namespace Prophet58.Height
noncomputable section
open Set Filter Topology Threshold

structure Cut (k m : ℕ) where
  orig : Maximizer k m
  B : ℝ
  hb : 1 ≤ B

namespace Cut
variable {k m : ℕ} (A : Cut k m)

def f (q : ℝ) := min (A.orig.f q) (A.orig.f 1 * (A.B * q))

theorem cont : Continuous A.f :=
  A.orig.cont.min (continuous_const.mul (continuous_const.mul continuous_id))

theorem mu_pos : 0 < A.orig.f 1 := A.orig.nn.trans_lt A.orig.strict

theorem zero : A.f 0 = 0 := by simp [f,min_eq_right A.orig.nn]

theorem one : A.f 1 = A.orig.f 1 := by
  rw [f,mul_one,min_eq_left (le_mul_of_one_le_right A.mu_pos.le A.hb)]

theorem mono : Monotone A.f := by
  intro x y h
  exact min_le_min (A.orig.mono h) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans A.hb)) A.mu_pos.le)

theorem concave (x y z : ℝ) (h : x+z=2*y) :
    A.f x + A.f z ≤ 2*A.f y := by
  change A.f x + A.f z ≤ 2 * min (A.orig.f y) (A.orig.f 1 * (A.B * y))
  rcases le_total (A.orig.f y) (A.orig.f 1 * (A.B * y)) with a | a
  · rw [min_eq_left a]
    exact (add_le_add (show A.f x ≤ A.orig.f x from min_le_left _ _)
      (show A.f z ≤ A.orig.f z from min_le_left _ _)).trans (A.orig.concave _ _ _ h)
  rw [min_eq_right a]
  refine (add_le_add (show A.f x ≤ A.orig.f 1*(A.B*x) from min_le_right _ _)
    (show A.f z ≤ A.orig.f 1*(A.B*z) from min_le_right _ _)).trans_eq ?_
  linear_combination A.orig.f 1 * A.B * h

def node (n i : ℕ) := A.f ((i:ℝ)/(n+1:ℝ))
def step (n i : ℕ) := ((n:ℝ)+1)*(A.node n (i+1) - A.node n i)

theorem step_nn (n i : ℕ) : 0 ≤ A.step n i := by
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (A.mono (div_le_div_of_nonneg_right (by simp) (by positivity)))

theorem step_mono (n : ℕ) : Antitone (A.step n) := by
  apply antitone_nat_of_succ_le
  intro i
  have e : A.node n i + A.node n (i+2) ≤ 2*A.node n (i+1) :=
    A.concave _ _ _ (by push_cast; ring)
  unfold step
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [e]

theorem total_step (n r : ℕ) :
    (∑ i ∈ Finset.range r, A.step n i) = ((n:ℝ)+1)*A.node n r := by
  induction r with
  | zero => simp [node,A.zero]
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,step]
    ring

theorem last_node (n : ℕ) : A.node n (n+1) = A.orig.f 1 := by
  simp [node,div_self (show (n:ℝ)+1 ≠ 0 by positivity),A.one]

def sample (n : ℕ) : Sample where
  atoms := A.step n
  nonneg := A.step_nn n
  sorted := A.step_mono n
  size := n+1
  nonempty := Nat.succ_pos n
  positive := by
    rw [total_step,last_node,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]
    exact A.mu_pos

theorem sample_total (n r : ℕ) :
    (A.sample n).total r / (A.sample n).size = A.node n r := by
  change (∑ i ∈ Finset.range r, A.step n i) / (↑(n+1:ℕ):ℝ) = _
  rw [total_step,Nat.cast_succ,mul_div_cancel_left₀ _ (by positivity)]

theorem mean_eq (n : ℕ) : mean (A.sample n).law = A.orig.f 1 := by
  rw [Sample.mean_eq,sample_total]
  exact A.last_node n

theorem capped (n i : ℕ) : (A.sample n).atoms i ≤ A.B*mean (A.sample n).law := by
  rw [mean_eq]
  refine ((A.step_mono n) (Nat.zero_le i)).trans ?_
  unfold step node
  rw [Nat.cast_zero,zero_div,A.zero,sub_zero,zero_add,Nat.cast_one]
  have hx : A.f (1/((n:ℝ)+1)) ≤ A.orig.f 1 * (A.B * (1/((n:ℝ)+1))) := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq ?_
  field_simp
  ring

theorem online_upper (n i j : ℕ) :
    online (A.sample n).law i j ≤ dp A.orig.f i j := by
  induction i generalizing j with
  | zero => exact le_rfl
  | succ i ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      obtain ⟨r,hr,e⟩ := (A.sample n).bellman i j
      rw [e,sample_total]
      change A.node n r + mix ((r:ℝ)/↑(n+1:ℕ)) _ _ ≤ _
      rw [Nat.cast_succ]
      have h : (r:ℝ)/(n+1:ℝ) ∈ unit := by
        refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr ?_⟩
        rw [one_mul]
        exact_mod_cast (show r ≤ n+1 from hr)
      exact (add_le_add (show A.node n r ≤ A.orig.f ((r:ℝ)/(n+1:ℝ)) from min_le_left _ _)
        (mix_mono h.1 h.2 (ih j) (ih (j+1)))).trans (lower A.orig.cont i j h)

theorem online_root (n : ℕ) :
    online (A.sample n).law (k+m+2) (k+1) ≤ 1 := by
  rw [show k+m+2 = k+1+(m+1) by omega]
  exact (A.online_upper n _ _).trans_eq A.orig.root

def minor (n : ℕ) (q : ℝ) := A.f (max 0 (q-1/((n:ℝ)+1)))

theorem minor_cont (n : ℕ) : Continuous (A.minor n) :=
  A.cont.comp (continuous_const.max (continuous_id.sub continuous_const))

theorem minor_range (n : ℕ) {q : ℝ} (hq : q ∈ unit) :
    |A.minor n q| ≤ A.f 1 := by
  have h := A.mono (le_max_left 0 (q-1/(n+1:ℝ)))
  rw [A.zero] at h
  rw [minor,abs_of_nonneg h]
  exact A.mono (max_le zero_le_one ((sub_le_self _ (by positivity)).trans hq.2))

theorem minor_bound (n : ℕ) {q : ℝ} (hq : q ∈ unit) :
    A.minor n q ≤ integrated (A.sample n).law q := by
  have hd : 0 < (n:ℝ)+1 := by positivity
  let r := ⌊((n:ℝ)+1)*q⌋₊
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
  rw [sample_total] at he
  exact (A.mono (max_le (by positivity) hu)).trans he

theorem minor_point {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => A.minor n q) atTop (𝓝 (A.f q)) := by
  have h : Tendsto (fun n : ℕ => max (0:ℝ) (q-1/(n+1:ℝ))) atTop (𝓝 q) := by
    simpa [max_eq_right hq.1.le] using
      (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := q)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (A.cont.tendsto q).comp h

theorem witness {z : ℝ} (hz : 0 < z) (h : 1 < z * supply k m A.f) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ A.B * mean D.law) ∧
      online D.law (k+m+2) (k+1) / prophet D.law (k+m+2) (k+1) < z := by
  have lim := supply_limit k m (B := A.f 1) A.minor_cont (fun n _ hq => A.minor_range n hq)
    (fun _ hq => A.minor_point hq)
  obtain ⟨n,hn⟩ := ((lim.const_mul z).eventually (lt_mem_nhds h)).exists
  refine ⟨A.sample n,A.capped n,?_⟩
  have w := (A.sample n).law.positive.trans_le (prophet_min _ (k+m+1) k)
  rw [div_lt_iff₀ w]
  have e := supply_mono k m (A.minor_cont n) (continuous_reward (A.sample n).law)
    (fun _ hq => A.minor_bound n hq)
  rw [interchange] at e
  exact lt_of_le_of_lt (A.online_root n) (lt_of_lt_of_le hn (mul_le_mul_of_nonneg_left e hz.le))

end Cut
end
end Prophet58.Height
