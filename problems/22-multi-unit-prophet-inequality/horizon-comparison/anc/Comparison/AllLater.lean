import Comparison.JointBill

/-! A single test at a finite pass budget can also certify an
unbounded interval. The limiting test is just a support line on
the pass side together with one scalar inequality. -/
namespace Prophet58.Encounter
open Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5600

variable {L j k m : ℕ}
  {M K s s₀ s₁ u v v₀ v₁ t t₀ t₁ δ δ₀ μ y p r P : ℝ}
  {W H : ℝ → ℝ}

structure End (L : ℕ) (t s u v y : ℝ) (W : ℝ → ℝ) : Prop where
  trial : Door L t 0 s u v
  right : ∀ z ∈ Icc y 1, W z ≤ W y+v*(z-y)

/-- P is the finite reference pass budget. At the other end we
only need a line above the later part of each profile. -/
theorem Bill.later (a : Bill L j t₀ δ₀ K P s₀ μ u v₀ y W H)
    (b : End L t₁ s₁ u v₁ y W)
    (pl : 0 ≤ p) (pr : p ≤ 1) (mp : 0 ≤ M) (c : M*p=P)
    (l : s=mix p s₀ s₁) (e : s*t=mix p (s₀*t₀) (s₁*t₁)) :
    Bill L j t (p*δ₀) K M s μ u (mix p v₀ v₁) y W H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have f := mix_mono pl pr a.trial.edge b.trial.edge
    unfold mix at f l e
    linarith only [l,e,f]
  · intro x hx
    have f := mix_mono pl pr (a.trial.bound x hx) (b.trial.bound x hx)
    unfold mix at f l e ⊢
    linarith only [f,congrArg (fun z => z*(1-kernel L x)) l,
      congrArg (fun z => z*x) e]
  intro x hx z hz w hw
  have f := a.price x hx z hz w hw
  have g := mul_le_mul_of_nonneg_left (b.right z hz)
    (mul_nonneg mp (sub_nonneg.mpr pr))
  rw [← c] at f
  unfold mix
  linarith only [f,g]

theorem Bill.unbounded (a : Bill L j t δ₀ K P s μ u v₀ y W H)
    (b : End L t s u v₁ y W) (pos : 0 < P) (r : P ≤ M)
    (e : P*δ₀=1) :
    ∃ v, Bill L j t (1/M) K M s μ u v y W H := by
  have mp := pos.trans_le r
  have f := a.later (t:=t) (s:=s) b (div_nonneg pos.le mp.le)
    ((div_le_one mp).mpr r) mp.le (mul_div_cancel₀ _ mp.ne')
    (by unfold mix;ring) (by unfold mix;ring)
  rw [div_mul_eq_mul_div,e] at f
  exact ⟨_,f⟩

/-- Propagate a certified limit over a selection interval. -/
theorem End.selection {u₀ u₁ : ℝ} (pl : 0 ≤ p) (pr : p ≤ 1)
    (a : End L t s₀ u₀ v y W) (b : End L t s₁ u₁ v y W) :
    End L t (mix p s₀ s₁) (mix p u₀ u₁) v y W := by
  refine ⟨⟨?_,?_⟩,a.right⟩
  · have f := mix_mono pl pr a.trial.edge b.trial.edge
    unfold mix at f ⊢
    linarith only [f]
  intro x hx
  have f := mix_mono pl pr (a.trial.bound x hx) (b.trial.bound x hx)
  unfold mix at f ⊢
  linarith only [f]

theorem End.time {u₀ u₁ : ℝ} {W₀ W₁ : ℝ → ℝ}
    (pl : 0 ≤ p) (pr : p ≤ 1)
    (a : End L t₀ s u₀ v₀ y W₀) (b : End L t₁ s u₁ v₁ y W₁) :
    End L (mix p t₀ t₁) s (mix p u₀ u₁) (mix p v₀ v₁) y
      (fun x => mix p (W₀ x) (W₁ x)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have f := mix_mono pl pr a.trial.edge b.trial.edge
    unfold mix at f ⊢
    linarith only [f]
  · intro x hx
    have f := mix_mono pl pr (a.trial.bound x hx) (b.trial.bound x hx)
    unfold mix at f ⊢
    linarith only [f]
  intro z hz
  have f := mix_mono pl pr (a.right z hz) (b.right z hz)
  unfold mix at f ⊢
  linarith only [f]

#print axioms Bill.unbounded
#print axioms End.selection
#print axioms End.time
end
end Prophet58.Encounter
