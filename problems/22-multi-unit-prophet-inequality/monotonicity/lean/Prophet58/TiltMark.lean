import Prophet58.TiltLayer

/-! Marking a calibrated schedule with any continuous splitting profile.
The visit measures, both exact masses and the pricing inequality survive. -/

namespace Prophet58.Tilt.Profile
noncomputable section
open MeasureTheory Set

variable {m : ℕ} (G : Profile m)

/-- The label at every history, including its support conditions.
This record is chosen once, before the splitting profile. -/
inductive Plan (cap : ℝ) : ℕ → ℕ → Functional → Type where
  | exhausted (b : ℕ) : Plan cap 0 b (fun _ => 0)
  | forced (j : ℕ) (P : Label) (hi : ∀ᵐ x ∂P.μ, cap ≤ x) :
      Plan cap (j+1) 0 (fun F => (j+1:ℝ)*P.avg F)
  | visit {j b : ℕ} {S R : Functional} (P : Label) (hp : 0 < P.rate)
      (hc : P.rate ≤ cap) (hi : ∀ᵐ x ∂P.μ, x ≤ cap)
      (hs : Plan cap j (b+1) S) (hr : Plan cap (j+1) b R) :
      Plan cap (j+1) (b+1) (join P S R)

/-- Retain all conditional selection rates, continuation branches,
unused observations and forced deficits. Only the posterior masses vary. -/
def Plan.matches {cap : ℝ} {j b : ℕ} {A : Functional} :
    Plan cap j b A → Tree → Prop
  | .exhausted c, .full l => l = c
  | .forced i P _, .forced j z => j = (i+1:ℝ) ∧ z = j*(1-P.rate)
  | .visit P _ _ _ S R, .step p _ _ s r =>
    p = P.rate ∧ S.matches s ∧ R.matches r
  | _,_ => False

structure Marked (cap : ℝ) (j b : ℕ) (y : ℝ) (A : Functional) (t : Tree) : Prop where
  fit : Fits j b t
  valid : Valid (m+2:ℝ) cap G.respond b y t
  lower : ∀ q, A (G.floorAt q) ≤ target (m+2:ℝ) q t
  take : A (fun x => x) + deficit t = j
  horizon : A (fun _ => 1) + unused t = (j:ℝ)+b
  prices : Priced cap b t A

theorem mark {cap : ℝ} {j b : ℕ} {A : Functional}
    (h : Plan cap j b A) (hc : cap < 1) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ (m+2:ℝ)) :
    ∃ t, h.matches t ∧ G.Marked cap j b y A t := by
  induction h generalizing y with
  | exhausted b =>
    refine ⟨.full b,rfl,.full b,.full hy hy' (by positivity),fun _ => le_rfl,?_,?_,?_⟩
    · simp [deficit]
    · simp [unused]
    intro F g e z he _ _
    simpa [sumFee,deficit] using mul_nonneg he (Nat.cast_nonneg (α := ℝ) b)
  | forced j P hi =>
    have h₀ : 0 ≤ (j+1:ℝ) := by positivity
    have h₁ := mul_nonneg h₀ (sub_nonneg.mpr (rate_range P).2)
    have h₂ := mul_le_of_le_one_right h₀ (sub_le_self 1 (rate_range P).1)
    refine ⟨.forced (j+1) ((j+1:ℝ)*(1-P.rate)),⟨rfl,rfl⟩,.forced j _,.forced hy hy' h₁ h₂,?_,?_,?_,?_⟩
    · intro q
      have l := mul_le_mul_of_nonneg_left (G.forced_label P q) h₀
      simp only [target]
      exact l.trans (le_of_eq (by ring))
    · simp only [deficit,Nat.cast_succ,Label.rate]
      ring
    · simp [unused,Label.avg]
    intro F g e z _ _ ht
    have h := mul_le_mul_of_nonneg_left (ht P hi) h₀
    simp only [sumFee,deficit,Nat.cast_zero,mul_zero,add_zero,zero_add]
    linarith only [h]
  | @visit j b S R P hp hu hi _ _ ihs ihr =>
    obtain ⟨u,hu',rule⟩ := G.policy (p := P.rate) hy'
    have hm : 0 ≤ (m:ℝ)+2 := by positivity
    have hw := mul_nonneg hm hu'.1
    have hw' := mul_le_of_le_one_right hm hu'.2
    obtain ⟨hz,hz'⟩ := G.range u hu'
    have hz'' : G.f u ≤ (m:ℝ)+2-1 := by linarith only [hz']
    obtain ⟨s,cs,ls⟩ := ihs hw hw'
    obtain ⟨r,cr,lr⟩ := ihr hz (by linarith only [hz'])
    refine ⟨.step P.rate (((m:ℝ)+2)*u) (G.f u) s r,⟨rfl,cs,cr⟩,
      .step P.rate (((m:ℝ)+2)*u) (G.f u) ls.fit lr.fit,?_,?_,?_,?_,?_⟩
    · have vr := lr.valid
      rw [← G.respond_at u] at vr hz'' rule ⊢
      exact .step hy hy' hp hu (hu.trans_lt hc) hz'' rule ls.valid vr
    · intro q
      exact add_le_add (G.floor_label P q hu')
        (mix_mono hp.le (hu.trans hc.le) (ls.lower q) (lr.lower q))
    · simp only [join,deficit]
      rw [add_assoc,← mix_add,ls.take,lr.take,Nat.cast_succ]
      unfold mix Label.rate
      ring
    · simp only [join,unused]
      rw [add_assoc,← mix_add,ls.horizon,lr.horizon]
      simp only [Label.avg,integral_const,measureReal_univ_eq_one,one_smul,Nat.cast_succ,mix]
      ring
    intro F g e z he h1 h2
    have bound := mix_mono hp.le (hu.trans hc.le)
        (ls.prices F g e z he h1 h2) (lr.prices F g e z he h1 h2)
    have h0 := h1 P hp hu hi
    simp only [sumFee,deficit,join,Nat.cast_succ,mix] at bound ⊢
    linarith only [bound,h0]

theorem masses {k : ℕ} {cap r : ℝ} {A : Functional} {t : Tree}
    (h : G.Marked cap (k+1) (m+2) (m+2:ℝ) A t) (hp : Pooled k m r A) :
    deficit t = (k+1:ℝ)*(1-r) ∧ unused t = ((k:ℝ)+m+3)*(1-r) := by
  have u := h.take
  have v := h.horizon
  rw [hp (fun x => x) continuous_id,aggregate_id] at u
  rw [hp (fun _ => 1) continuous_const,aggregate_one] at v
  push_cast at u v
  constructor <;> linarith only [u,v]

end
end Prophet58.Tilt.Profile
