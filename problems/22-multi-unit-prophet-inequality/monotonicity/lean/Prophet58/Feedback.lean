import Prophet58.Labels
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Construction of a feasible marked tree, including clipped histories.
The incoming mass equation is a polynomial in the multiplier cutoff d. -/

namespace Prophet58
noncomputable section
open Set MeasureTheory

def takeMass (m : ℕ) (d : ℝ) := ((m:ℝ)+2)*d^(m+1)
def passMass (m : ℕ) (d : ℝ) := ((m:ℝ)+1)*d^(m+2)
def feedback (m : ℕ) (w : ℝ) :=
  passMass m ((w/(m+2:ℝ)) ^ (((m+1:ℕ):ℝ)⁻¹))

theorem feedback_at (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    feedback m (takeMass m d) = passMass m d := by
  unfold feedback takeMass
  rw [mul_div_cancel_left₀ _ (by positivity), Real.pow_rpow_inv_natCast hd (by omega)]

theorem take_range (m : ℕ) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    0 ≤ takeMass m d ∧ takeMass m d ≤ (m+2:ℝ) := by
  unfold takeMass
  exact ⟨mul_nonneg (by positivity) (pow_nonneg hd.1 _),
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.1 hd.2)⟩

theorem pass_range (m : ℕ) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    0 ≤ passMass m d ∧ passMass m d ≤ (m+2:ℝ)-1 := by
  unfold passMass
  rw [show (m:ℝ)+2-1=m+1 by ring]
  exact ⟨mul_nonneg (by positivity) (pow_nonneg hd.1 _),
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.1 hd.2)⟩

theorem feedback_zero (m : ℕ) : feedback m 0 = 0 := by
  simpa [takeMass,passMass] using feedback_at m (le_refl (0:ℝ))

def incoming (m : ℕ) (p d : ℝ) := req p (takeMass m d) (passMass m d)

theorem endpoints (m : ℕ) (p : ℝ) :
    incoming m p 0 = 1-p ∧ incoming m p 1 = (m+2:ℝ) := by
  simp [incoming,req,mix,takeMass,passMass]
  ring

theorem increasing (m : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    StrictMonoOn (incoming m p) (Icc 0 1) := by
  intro x hx y _ h
  have hs : takeMass m x < takeMass m y :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hx.1 (by omega)) (by positivity)
  have hr : passMass m x ≤ passMass m y :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 h.le _) (by positivity)
  have h₁ := mul_lt_mul_of_pos_left hs hp
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp')
  unfold incoming req mix
  linarith only [h₁,h₂]

theorem solve_incoming (m : ℕ) {p y : ℝ} (hy : 1-p ≤ y) (hy' : y ≤ (m+2:ℝ)) :
    ∃ d ∈ Icc (0:ℝ) 1, incoming m p d = y := by
  have h : Continuous (incoming m p) := by
    unfold incoming req mix takeMass passMass
    fun_prop
  apply intermediate_value_Icc zero_le_one h.continuousOn
  rw [(endpoints m p).1,(endpoints m p).2]
  exact ⟨hy,hy'⟩

theorem policy_step (m : ℕ) {p y : ℝ} (hy : y ≤ (m+2:ℝ)) :
    ∃ d ∈ Icc (0:ℝ) 1,
      y = req p (takeMass m d) (feedback m (takeMass m d)) ∨
      (y ≤ 1-p ∧ takeMass m d=0 ∧ feedback m (takeMass m d)=0) := by
  rcases le_total (1-p) y with h | h
  · obtain ⟨d,hd,e⟩ := solve_incoming m h hy
    exact ⟨d,hd,Or.inl (by rw [feedback_at m hd.1]; exact e.symm)⟩
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,Or.inr ⟨h,?_⟩⟩
    simp [takeMass,feedback_zero]

/-- The functional is the sum of the conditional integrals over the live
positions, with their visit probabilities. In a forced suffix use the
average of the probability measures over its positions. -/
inductive Schedule (cap : ℝ) : ℕ → ℕ → Functional → Prop where
  | exhausted (b : ℕ) : Schedule cap 0 b (fun _ => 0)
  | forced (j : ℕ) (P : Label) (hi : ∀ᵐ x ∂P.μ, cap ≤ x) :
      Schedule cap (j+1) 0 (fun F => (j+1:ℝ)*P.avg F)
  | visit {j b : ℕ} {S R : Functional} (P : Label) (hp : 0 < P.rate)
      (hc : P.rate ≤ cap) (hi : ∀ᵐ x ∂P.μ, x ≤ cap)
      (hs : Schedule cap j (b+1) S) (hr : Schedule cap (j+1) b R) :
      Schedule cap (j+1) (b+1) (join P S R)

/-- A bound paid per rejection, a test of the pooled labels and a
rebate proportional to the forced deficit. The test may have distinct
formulas on the two sides of the support cut. -/
def Priced (cap : ℝ) (b : ℕ) (t : Tree) (A : Functional) : Prop :=
  ∀ (F g : ℝ → ℝ) (e z : ℝ), 0 ≤ e →
    (∀ P : Label, 0 < P.rate → P.rate ≤ cap → (∀ᵐ x ∂P.μ, x ≤ cap) →
      g P.rate ≤ P.avg F + e*(1-P.rate)) →
    (∀ P : Label, (∀ᵐ x ∂P.μ, cap ≤ x) → z*(1-P.rate) ≤ P.avg F) →
    sumFee g t + z*deficit t ≤ A F + e*b

theorem mark {cap : ℝ} {j b : ℕ} {A : Functional}
    (h : Schedule cap j b A) (hc : cap < 1) (m : ℕ)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (m+2:ℝ)) :
    ∃ t, Fits j b t ∧ Valid (m+2) cap (feedback m) b y t ∧ Allocated m t A ∧
      Priced cap b t A := by
  induction h generalizing y with
  | exhausted b =>
    refine ⟨.full b, .full b, .full hy hy' (by positivity), .full _, ?_⟩
    intro F g e z he _ _
    simpa [sumFee,deficit] using mul_nonneg he (Nat.cast_nonneg (α := ℝ) b)
  | forced j P hi =>
    have h₀ : 0 ≤ (j+1:ℝ) := by positivity
    have h₁ := mul_nonneg h₀ (sub_nonneg.mpr (rate_range P).2)
    have h₂ := mul_le_of_le_one_right h₀ (sub_le_self 1 (rate_range P).1)
    refine ⟨_,.forced j _,.forced hy hy' h₁ h₂,.forced _ P h₀,?_⟩
    intro F g e z _ _ ht
    have h := mul_le_mul_of_nonneg_left (ht P hi) h₀
    simp only [sumFee,deficit,Nat.cast_zero,mul_zero,add_zero,zero_add]
    linarith only [h]
  | @visit j b S R P hp hu hi _ _ ihs ihr =>
    obtain ⟨d,hd,rule⟩ := policy_step (p := P.rate) m hy'
    obtain ⟨hw,hw'⟩ := take_range m hd
    obtain ⟨hz,hz'⟩ := pass_range m hd
    obtain ⟨s,fs,vs,as,ls⟩ := ihs hw hw'
    obtain ⟨r,fr,vr,ar,lr⟩ := ihr hz (by linarith only [hz'])
    refine ⟨_,.step P.rate (takeMass m d) (passMass m d) fs fr,?_,.step P d hd.1 hd.2 as ar,?_⟩
    · rw [← feedback_at m hd.1] at hz' vr ⊢
      exact .step hy hy' hp hu (hu.trans_lt hc) hz' rule vs vr
    intro F g e z he h1 h2
    have bound := mix_mono hp.le (hu.trans hc.le)
        (ls F g e z he h1 h2) (lr F g e z he h1 h2)
    have h0 := h1 P hp hu hi
    simp only [sumFee,deficit,join,Nat.cast_succ,mix] at bound ⊢
    linarith only [bound,h0]

end
end Prophet58
