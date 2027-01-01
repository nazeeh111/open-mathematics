import Comparison.ContactOrder
import Comparison.Race

/-! A calibrated tree can be chosen with the same probability at all
histories reaching a given state. Its incoming deletion state may still
depend on the entire history. -/
namespace Prophet58.Race
open Set MeasureTheory Threshold
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

inductive Runs (p : Field) : ℕ → ℕ → Tree → Prop where
  | done (b : ℕ) (w : ℝ) : Runs p 0 b (.full w)
  | all (j : ℕ) (v w : ℝ) : Runs p (j+1) 0 (.forced v w)
  | next {i b : ℕ} {s r : Tree} {w z : ℝ} :
      Runs p i (b+1) s → Runs p (i+1) b r →
      Runs p (i+1) (b+1) (.step (p i b) w z s r)

structure Shape (K M : ℕ) (p : Field) : Prop where
  live : ∀ i < K, ∀ b < M, p i b ∈ Ioo (0:ℝ) 1
  grows : ∀ i j, i ≤ j → j < K → ∀ b < M, p i b ≤ p j b

variable {k m t : ℕ} {A : Maximizer k t} {B : Balanced A} (R : Matched B)

def rates : Field := fun i b => (R.labels i (b+1)).rate

theorem regular : Shape (k+1) (t+1) (rates R) :=
  ⟨fun i _ b _ => R.interior_rate i b,fun _ _ h e _ f =>
    R.monotone h (Nat.le_of_lt_succ e) (Nat.le_of_lt_succ f)⟩

theorem realize (m j b : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (m+2:ℝ)) :
    ∃ a, Fits j b a ∧ Valid (m+2) A.p (feedback m) b y a ∧
      Allocated m a (policy R.labels j b) ∧ Runs (rates R) j b a ∧
      Priced A.p b a (policy R.labels j b) := by
  induction j generalizing b y with
  | zero =>
    rw [policy]
    refine ⟨.full b,.full b,.full hy hy' (by positivity),.full _,.done _ _,?_⟩
    intro F g e z he _ _
    simpa [sumFee,deficit] using mul_nonneg he (Nat.cast_nonneg (α := ℝ) b)
  | succ j ihs =>
    induction b generalizing y with
    | zero =>
      let P := R.labels j 0
      have hi : ∀ᵐ x ∂P.μ, A.p ≤ x := R.terminal _ rfl
      have h₀ : 0 ≤ (j+1:ℝ) := by positivity
      have h₁ := mul_nonneg h₀ (sub_nonneg.mpr (rate_range P).2)
      have h₂ := mul_le_of_le_one_right h₀ (sub_le_self 1 (rate_range P).1)
      rw [policy]
      refine ⟨_,.forced j _,.forced hy hy' h₁ h₂,.forced _ P h₀,.all _ _ _,?_⟩
      intro F g e z _ _ ht
      have h := mul_le_mul_of_nonneg_left (ht P hi) h₀
      dsimp only [P] at h
      simp only [sumFee,deficit,Nat.cast_zero,mul_zero,add_zero,zero_add]
      linarith only [h]
    | succ b ihr =>
      let P := R.labels j (b+1)
      have eb : 0 < (Matched.atState (k:=k) (m:=t) j (b+1)).2.val :=
        lt_min (Nat.succ_pos _) (Nat.succ_pos _)
      have hi : ∀ᵐ x ∂P.μ, x ≤ A.p := R.interior _ eb
      have hp : 0 < P.rate := R.rate_pos _
      have hu : P.rate ≤ A.p := R.rate_cap _ eb
      have hc := R.cap_strict
      obtain ⟨d,hd,rule⟩ := policy_step (p:=P.rate) m hy'
      obtain ⟨hw,hw'⟩ := take_range m hd
      obtain ⟨hz,hz'⟩ := pass_range m hd
      obtain ⟨s,fs,vs,as,us,ls⟩ := ihs (b+1) hw hw'
      obtain ⟨r,fr,vr,ar,ur,lr⟩ := ihr hz (by linarith only [hz'])
      rw [policy]
      refine ⟨_,.step P.rate (takeMass m d) (passMass m d) fs fr,?_,.step P d hd.1 hd.2 as ar,
        .next us ur,?_⟩
      · rw [← feedback_at m hd.1] at hz' vr ⊢
        exact .step hy hy' hp hu (hu.trans_lt hc) hz' rule vs vr
      intro F g e z he h1 h2
      have bound := mix_mono hp.le (hu.trans hc.le)
        (ls F g e z he h1 h2) (lr F g e z he h1 h2)
      have h0 := h1 P hp hu hi
      simp only [sumFee,deficit,join,Nat.cast_succ,mix] at bound ⊢
      dsimp only [P] at bound h0 ⊢
      linarith only [bound,h0]

theorem choose_plan (k m : ℕ) :
    ∃ (C : Calibration k m) (p : Field), Runs p (k+1) (m+2) C.t ∧ Shape (k+1) (m+2) p := by
  obtain ⟨A⟩ := maximizer k (m+1)
  obtain ⟨B⟩ := balanced A
  obtain ⟨R⟩ := match_all B
  have pool : Pooled k m (val (k+1) (k+m+3)) (policy R.labels (k+1) (m+2)) := by
    intro f hf
    have z := R.total ⟨f,hf⟩
    change supply k (m+1) f = supply k (m+1) A.f * policy R.labels (k+1) (m+2) f at z
    rw [supplied k m f] at z
    have a : val (k+1) (k+m+3) = (supply k (m+1) A.f)⁻¹ := by
      rw [show k+m+3=k+(m+1)+2 by omega,A.sharp]
    rw [a,z,← mul_assoc,inv_mul_cancel₀ A.fee_pos.ne',one_mul]
  obtain ⟨a,f,u,c,v,l⟩ := realize R m (k+1) (m+2)
    (show 0 ≤ (m+2:ℝ) by positivity) le_rfl
  exact ⟨⟨A.p,⟨A.pos,R.cap_strict⟩,_,R.available _ _,pool,a,f,u,c,l⟩,_,v,regular R⟩

#print axioms choose_plan
end
end Prophet58.Race
