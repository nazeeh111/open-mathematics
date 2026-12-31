import Comparison.PanelCost
import Comparison.Bound
import Comparison.Truncated

/-! A four-corner comparison, followed by its application to the two
original infima. Only the scalar allowance for the total charge remains
to be checked after the local inequalities and the terminal data. -/
namespace Prophet58.Encounter
open Set MeasureTheory IID Channel
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500

variable {L j k m b : ℕ}
  {t K M p q h s μ u v y δ : ℝ} {W U H : ℝ → ℝ}

/-- The inverse scale s may depend on both budgets. The take slope u
depends only on the selection budget, the pass slope v only on the
pass budget. This restriction concerns a single parent level and time. -/
theorem rectangle {K₀ K₁ M₀ M₁ δ₀ δ₁ u₀ u₁ v₀ v₁ r a : ℝ}
    {s₀₀ s₀₁ s₁₀ s₁₁ μ₀₀ μ₀₁ μ₁₀ μ₁₁ : ℝ}
    (pl : 0 ≤ p) (pr : p ≤ 1) (ql : 0 ≤ q) (qr : q ≤ 1)
    (rl : 0 ≤ r) (rr : r ≤ 1) (al : 0 ≤ a) (ar : a ≤ 1)
    (hp : K=mix p K₀ K₁) (hq : M=mix q M₀ M₁)
    (rp : K*r=p*K₀) (aq : M*a=q*M₀)
    (e₀ : M₀*δ₀=1) (e₁ : M₁*δ₁=1)
    (c₀₀ : Bill L j t δ₀ K₀ M₀ s₀₀ μ₀₀ u₀ v₀ y W H)
    (c₀₁ : Bill L j t δ₁ K₀ M₁ s₀₁ μ₀₁ u₀ v₁ y W H)
    (c₁₀ : Bill L j t δ₀ K₁ M₀ s₁₀ μ₁₀ u₁ v₀ y W H)
    (c₁₁ : Bill L j t δ₁ K₁ M₁ s₁₁ μ₁₁ u₁ v₁ y W H) :
    M*mix a δ₀ δ₁=1 ∧
    Bill L j t (mix a δ₀ δ₁) K M
      (mix a (mix r s₀₀ s₁₀) (mix r s₀₁ s₁₁))
      (mix q (mix p μ₀₀ μ₁₀) (mix p μ₀₁ μ₁₁))
      (mix r u₀ u₁) (mix a v₀ v₁) y W H := by
  refine ⟨?_,Bill.passes ql qr hq al ar aq (Bill.selection pl pr hp rl rr rp c₀₀ c₁₀)
    (Bill.selection pl pr hp rl rr rp c₀₁ c₁₁)⟩
  have e : M*(1-a)=(1-q)*M₁ := by rw [mul_sub,mul_one,aq,hq,mix]; ring
  rw [mix,mul_add,← mul_assoc M a,← mul_assoc M (1-a),aq,e,mul_assoc q,
      mul_assoc (1-q),e₀,e₁]
  ring

theorem Bill.use (a : Bill L j t δ K M s μ u v y W H)
    (aK : 0 < K) (aM : 0 < M)
    (pl : 0 ≤ p) (pr : p < 1)
    {x z : ℝ} (h : x ∈ Icc 0 y) (g : z ∈ Icc y 1)
    (r : H z ≤ M*(W z-U z)) :
    p*(W x+u*(y-x))+(1-p)*(U z+v*(y-z)) ≤
      W y+Support.factor K M μ j * pay j p := by
  have d := sub_pos.mpr pr
  let l := M/K * odds p
  have f : 0 ≤ l := by unfold l odds; positivity
  have l₀ : (1-p)*(l*K)=M*p := by
    unfold l odds
    field_simp
    ring
  have l₁ : (1-p)*(μ*l^(j+1)) = M*(Support.factor K M μ j * pay j p) := by
    unfold l Support.factor pay
    rw [mul_pow]
    field_simp
    ring
  have e := mul_le_mul_of_nonneg_left
    ((a.price _ h _ g l f).trans (add_le_add r (le_refl _))) d.le
  rw [mul_add,← mul_assoc _ (l*K),l₀,mul_add (1-p),l₁] at e
  apply le_of_mul_le_mul_left _ aM
  linarith only [e]

structure Coverage (k m j : ℕ) (s μ : ℝ) (V : ℕ → ℝ → ℝ) : Prop where
  scale : 0 < s
  base : ∀ b, 0 ≤ V b 0
  final : 0 ≤ V 0 1
  sites : ∀ b, b < m+2 → ∀ y ∈ Icc (0:ℝ) 1, ∃ (L : ℕ) (t δ u v : ℝ) (H : ℝ → ℝ),
    0 < L ∧ L ≤ m+2 ∧ ((m:ℝ)+2)*δ=1 ∧ ((m:ℝ)+2)*t=b+1 ∧
    (∀ z ∈ Icc y 1, H z ≤ ((m:ℝ)+2)*(V (b+1) z-V b z)) ∧
    Bill L j t δ (k+1) (m+2) s μ u v y (V (b+1)) H

variable {V : ℕ → ℝ → ℝ}
theorem Coverage.valid (a : Coverage k m j s μ V) (cap : ℝ) :
    Barrier m cap (Support.price k m j s μ) (fun _ b x => V b x/s) := by
  have ps := a.scale
  refine ⟨fun b => div_nonneg (a.base b) ps.le,fun _ => div_nonneg a.final ps.le,?_⟩
  intro _ b hb p pl _ pr x y z hl h g gr
  obtain ⟨L,t,δ,u,v,H,l,r,dt,tm,delta,q⟩ := a.sites b hb y ⟨hl.trans h,g.trans gr⟩
  have c := q.use (by positivity) (by positivity) pl.le pr ⟨hl,h⟩ ⟨g,gr⟩ (delta _ ⟨g,gr⟩)
  obtain ⟨d,hd,f⟩ := majorant (q.trial.atStep l r ps.le dt tm) pl.le pr.le h g
  refine ⟨d,hd,?_⟩
  unfold Support.price mix
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  apply le_of_mul_le_mul_left _ ps
  rw [mul_add,mul_div_cancel₀ _ ps.ne',mul_div_cancel₀ _ ps.ne']
  linarith only [f,c]

theorem Coverage.fund (a : Coverage k m j s μ V) (C : Calibration k m)
    {saving : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1,
      V (m+2) x + Support.factor (k+1) (m+2) μ j * sumFee (pay j) C.t ≤
        s*(deficit C.t-saving)) :
    Affordable k m (val (k+1) (k+m+3)) saving C.J := by
  apply (a.valid _).transfer C
  intro x hx
  rw [Support.total_price,← add_div,div_le_iff₀ a.scale,mul_comm _ s]
  exact h _ hx

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem Coverage.comparison (a : Coverage k m j s μ V) (C : Calibration k m)
    {saving : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, V (m+2) x +
      Support.factor (k+1) (m+2) μ j * sumFee (pay j) C.t ≤
        s*(deficit C.t-saving)) (e : 0 ≤ saving) :
    saving / (((m:ℝ)+2)*((k:ℝ)+m+2)) ≤
      seededValue ν (k+1) (k+m+2) - seededValue ν' (k+1) (k+m+3) :=
  seeded ν ν' C (a.fund C h) e

#print axioms rectangle
#print axioms Coverage.comparison
end
end Prophet58.Encounter
