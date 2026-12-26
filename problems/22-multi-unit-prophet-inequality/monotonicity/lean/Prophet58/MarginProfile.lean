import Prophet58.MarginCurve
import Prophet58.MarginInterior

/-! A local test for a pair in a continuous region. The ordinates
below encode finitely many piecewise quadratic functions. In the
transition test the only real variables are p and v. -/
namespace Prophet58.Margin
noncomputable section
open Set MeasureTheory Threshold Calibration
set_option maxHeartbeats 600000

structure Profile where
  intercept : ℝ
  slope : ℝ
  knots : Finset ℝ
  bend : ℝ → ℝ

def Profile.atPoint (f : Profile) (x : ℝ) :=
  f.intercept + f.slope*x + ∑ s ∈ f.knots, f.bend s * hinge s x ^ 2

def Profile.valid (m : ℕ) (A : ℕ → Profile) (q e : ℝ) (F : Curve 1) : Prop :=
  (∀ b, b ≤ m+2 → ∀ x ∈ Icc 0 (m+2:ℝ), 0 ≤ (A b).atPoint x) ∧
  (∀ x ∈ Icc 0 (m+2:ℝ), x ≤ (A 0).atPoint x) ∧
  ∀ b, b < m+2 → ∀ p, 0 < p → p ≤ q → p < 1 → ∀ v ∈ unit,
    mix p ((A (b+1)).atPoint (takeMass m v)) ((A b).atPoint (passMass m v)) ≤
      (A (b+1)).atPoint (incoming m p v) + (F.H p + e*(1-p))

def profileTest (k m : ℕ) (c : ℝ) : Prop :=
  ∃ (q R e : ℝ) (F : Curve 1) (A : ℕ → Profile),
    q ∈ unit ∧ 1-Moment.estimate (k+1) (m+2)/(k+1:ℝ) ≤ R ∧
    (m+2:ℝ)*R*polynomial k q (m+2) ≤ Moment.estimate (k+1) (m+2) ∧
    0 ≤ e ∧ Profile.valid m A q e F ∧
    (A (m+2)).atPoint (m+2:ℝ) + R*((k+m+3:ℝ)*F.total k (m+1)) + e*(m+2:ℝ) ≤ c

variable {k m : ℕ} {q e c : ℝ} {A : ℕ → Profile} {F : Curve 1}

def state (m : ℕ) (A : ℕ → Profile) (b : ℕ) := (A (min b (m+2))).atPoint

theorem profile_envelope (h : Profile.valid m A q e F) (hq : q ≤ 1) (he : 0 ≤ e) :
    Envelope (m+2:ℝ) q (feedback m) (fun x => F.H x + e*(1-x)) (state m A) := by
  refine ⟨fun b x hx hy => h.1 _ (min_le_right _ _) _ ⟨hx,hy⟩,?_,?_,?_⟩
  · intro x hx hy
    simpa only [state,Nat.zero_min] using h.2.1 _ ⟨hx,hy⟩
  · intro p _ h1
    exact add_nonneg (F.H_nn p) (mul_nonneg he (sub_nonneg.mpr (h1.trans hq)))
  intro b p w hb hp h1 h2 hw hw' _ _ _
  have u : b+1 ≤ m+2 := by exact_mod_cast hb
  have t : Continuous (takeMass m) := by unfold takeMass;fun_prop
  obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc zero_le_one t.continuousOn
    (show w ∈ Icc (takeMass m 0) (takeMass m 1) from by
      simpa [takeMass] using And.intro hw hw')
  simp only [state,min_eq_left u,min_eq_left (Nat.le_of_succ_le u),feedback_at m hv.1]
  exact h.2.2 b u p hp h1 h2 v hv

theorem Curve.full (F : Curve 1) (k m : ℕ) :
    aggregate k m F.H = (k+m+3:ℝ)*F.total k (m+1) := by
  rw [← F.H_total,aggregate,bill]
  simp only [density,mul_assoc,intervalIntegral.integral_const_mul]

theorem profile_sound (h : profileTest k m c) : Interior k m c := by
  obtain ⟨q,R,e,F,A,hq,hr,hp,he,ok,price⟩ := h
  rw [polynomial_eq] at hp
  refine ⟨q,R,e,fun x => F.H x + e*(1-x),F.H,state m A,hq,hr,hp,profile_envelope ok hq.2 he,
    he,F.H_cont,F.H_convex q,fun u _ => F.H_nn u,fun _ _ _ => le_rfl,?_⟩
  rwa [state,min_self,F.full]

end
end Prophet58.Margin
