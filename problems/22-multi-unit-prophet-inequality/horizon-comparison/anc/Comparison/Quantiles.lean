import Comparison.TailOrder

/-! Monotonicity of the share of a power moment carried by a given
upper fraction of a beta distribution. Both exponents may vary. -/
namespace Prophet58.Share
noncomputable section
open Set MeasureTheory Threshold Calibration
set_option maxHeartbeats 1900000

variable {k m j K M : ℕ} {p q x : ℝ}

theorem transfer {a b c d l h : ℝ}
    (hl : 0 < l) (hh : 0 ≤ h)
    (e : h*(a-b) = l*(c-d)) {u v : ℝ}
    (f : h*(b-u) ≤ l*(d-v)) (g : u ≤ a) : v ≤ c := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [e,f,mul_le_mul_of_nonneg_left g hh]

theorem low_pos (k m j : ℕ) (hp : p ∈ Ico (0:ℝ) 1) :
    0 < low k m j p := mul_pos (norm_pos _ _) (pow_pos (sub_pos.mpr hp.2) _)

theorem high_nn (k m j : ℕ) (hp : p ∈ Ico (0:ℝ) 1) :
    0 ≤ high k m j p := mul_nonneg (norm_pos _ _).le (pow_nonneg hp.1 _)

theorem one_more_slot (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (e : betaTail (k+1) (m+j) q ≤ betaTail k (m+j) p) :
    betaTail (k+1+j) m q ≤ betaTail (k+j) m p := by
  have c := select_contact k m j p
  have f := tangent (k+1) m j hp hq
  exact transfer (low_pos _ _ _ hp) (high_nn _ _ _ hp)
    (by linarith only [c]) f e

theorem one_more_pass (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (e : betaTail k (m+1+j) q ≤ betaTail k (m+j) p) :
    betaTail (k+j) (m+1) q ≤ betaTail (k+j) m p :=
  transfer (low_pos _ _ _ hp) (high_nn _ _ _ hp)
    (reject_contact k m j p) (tangent _ _ _ hp hq) e

theorem exists_threshold (k m : ℕ) (v : x ∈ Ioc (0:ℝ) 1) :
    ∃ u ∈ Ico (0:ℝ) 1, betaTail k m u = x := by
  have f : Continuous (betaTail k m) := by
    have e : betaTail k m = fun p => Geom.short (1-p) (k+m+1) (k+1) :=
      funext fun p => Geom.beta_binomial p k m
    rw [e]
    unfold Geom.short
    fun_prop
  have l : betaTail k m 0 = 1 := Beta.normalized k m
  have h : betaTail k m 1 = 0 := by simp [betaTail]
  have y : x ∈ Icc (betaTail k m 1) (betaTail k m 0) := by
    rw [l,h]
    exact ⟨v.1.le,v.2⟩
  obtain ⟨u,t,r⟩ := intermediate_value_Icc' zero_le_one f.continuousOn y
  refine ⟨u,⟨t.1,lt_of_le_of_ne t.2 ?_⟩,r⟩
  intro q
  rw [q,h] at r
  exact v.1.ne r

theorem interior (k m : ℕ) (hp : p ∈ Ico (0:ℝ) 1) :
    betaTail k m p ∈ Ioc (0:ℝ) 1 := by
  refine ⟨mul_pos (norm_pos _ _) ?_, (Affine.tail_anti (by norm_num) hp.1 hp.2.le).trans_eq
    (show betaTail k m 0 = 1 from Beta.normalized k m)⟩
  obtain ⟨y,l,h⟩ := exists_between hp.2
  refine intervalIntegral.integral_pos hp.2 (dens_cont k m).continuousOn ?_ ?_
  · intro a ha
    exact weight_pos k m ⟨hp.1.trans ha.1.le,ha.2⟩
  exact ⟨y,⟨l.le,h.le⟩,mul_pos (pow_pos (hp.1.trans_lt l) _) (pow_pos (sub_pos.mpr h) _)⟩

theorem slots (u : k ≤ K)
    (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Ico (0:ℝ) 1)
    (e : betaTail K (m+j) q ≤ betaTail k (m+j) p) :
    betaTail (K+j) m q ≤ betaTail (k+j) m p := by
  induction K,u using Nat.le_induction generalizing q with
  | base =>
    have h := tangent k m j hp ⟨hq.1,hq.2.le⟩
    apply le_of_mul_le_mul_left _ (low_pos k m j hp)
    linarith only [h,mul_le_mul_of_nonneg_left e (high_nn k m j hp)]
  | succ K h ih =>
    obtain ⟨u,r,t⟩ := exists_threshold K (m+j) (interior (K+1) (m+j) hq)
    exact (one_more_slot r ⟨hq.1,hq.2.le⟩ t.ge).trans (ih r (t.le.trans e))

theorem passes (u : m ≤ M)
    (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Ico (0:ℝ) 1)
    (e : betaTail k (M+j) q ≤ betaTail k (m+j) p) :
    betaTail (k+j) M q ≤ betaTail (k+j) m p := by
  induction M,u using Nat.le_induction generalizing q with
  | base => exact slots le_rfl hp hq e
  | succ M h ih =>
    obtain ⟨u,r,t⟩ := exists_threshold k (M+j) (interior k (M+1+j) hq)
    exact (one_more_pass r ⟨hq.1,hq.2.le⟩ t.ge).trans (ih r (t.le.trans e))

theorem corner (v : k ≤ K) (u : m ≤ M)
    (hp : p ∈ Ico (0:ℝ) 1) (hq : q ∈ Ico (0:ℝ) 1)
    (e : betaTail K (M+j) q ≤ betaTail k (m+j) p) :
    betaTail (K+j) M q ≤ betaTail (k+j) m p := by
  obtain ⟨z,r,t⟩ := exists_threshold K (m+j) (interior K (M+j) hq)
  exact (passes u r hq t.ge).trans (slots v hp r (t.le.trans e))

#print axioms corner
end
end Prophet58.Share
