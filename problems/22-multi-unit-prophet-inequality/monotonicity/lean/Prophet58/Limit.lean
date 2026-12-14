import Prophet58.Assembly
import Mathlib.Topology.Order.MonotoneConvergence

/-! Telescoping the quantitative comparison. This module makes the
implication from the adjacent estimate to the all-horizon corollary explicit. -/

namespace Prophet58
noncomputable section
open Real Filter Topology

def tailGain (k n : ℕ) : ℝ := (√(k:ℝ)/1000)/n

theorem simple_gain {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    tailGain k n - tailGain k (n+1) ≤ requested k n := by
  have he : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < n := hk.trans_le hn
  have ht : 0 < (n:ℝ)+1-k := by linarith
  have hp : 0 < (n:ℝ) := by positivity
  unfold requested tailGain
  rw [Nat.cast_succ]
  have hx : (k:ℝ)/((n:ℝ)+1)^2 ≤ (k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+1-k)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have hr := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)] at hr
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1/(1000*(n:ℝ))))
  field_simp
  ring

theorem value_nn {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) : 0 ≤ val k n := by
  apply val_lower
  intro L
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => omega
    | succ n =>
      exact div_nonneg (online_nonnegative _ _ _) (L.positive.le.trans (prophet_min L n k))

def beta (k : ℕ) := ⨅ i : ℕ, val k (k+i)

theorem limit_corollary {k : ℕ} (hk : 0 < k)
    (step : ∀ n, k ≤ n → requested k n ≤ val k n - val k (n+1)) :
    StrictAnti (fun i : ℕ => val k (k+i)) ∧
    Tendsto (val k) atTop (𝓝 (beta k)) ∧
    ∀ n, k ≤ n → beta k + tailGain k n ≤ val k n := by
  let f := fun i : ℕ => val k (k+i)
  have h : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have u := lt_of_lt_of_le (requested_pos hk (Nat.le_add_right k i))
      (step (k+i) (Nat.le_add_right _ _))
    exact sub_pos.mp u
  have b : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact value_nn hk (Nat.le_add_right _ _)
  have hf : Tendsto f atTop (𝓝 (beta k)) := tendsto_atTop_ciInf h.antitone b
  refine ⟨h,?_,?_⟩
  · have he : (val k) =ᶠ[atTop] (fun n => f (n-k)) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      simp only [f,Nat.add_sub_of_le hn]
    exact (hf.comp (tendsto_sub_atTop_nat k)).congr' he.symm
  · have e : Antitone (fun i : ℕ => f i - tailGain k (k+i)) := by
      apply antitone_nat_of_succ_le
      intro i
      have z := (simple_gain hk (Nat.le_add_right k i)).trans (step (k+i) (by omega))
      simp only [f,← Nat.add_assoc]
      linarith only [z]
    have q : Tendsto (fun i : ℕ => ((k+i:ℕ):ℝ)) atTop atTop := by
      apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
      intro i
      exact Nat.cast_le.mpr (Nat.le_add_left i k)
    have g : Tendsto (fun i : ℕ => tailGain k (k+i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop q
    intro n hn
    have u := le_of_tendsto (hf.sub g)
      ((eventually_ge_atTop (n-k)).mono fun _ hi => e hi)
    simp only [f,Nat.add_sub_of_le hn,sub_zero] at u
    exact le_sub_iff_add_le.mp u

end
end Prophet58
