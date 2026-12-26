import Prophet58.MarginMenu
import Prophet58.AffineSingle

/-! Finitely many adjacent tests certify the whole price interval.
Each endpoint can use a different pair of enlarged displacements. -/
namespace Prophet58.Margin.Menu
noncomputable section
open Set Affine
set_option maxHeartbeats 600000

variable {D E : Samples} {p x c G u v : ℝ} {L : ℕ} (a : Menu)

def Neighbours (u v : ℝ) : Prop :=
  u ∈ a.knots ∧ v ∈ a.knots ∧ u ≤ v ∧ ∀ s ∈ a.knots, s ≤ u ∨ v ≤ s

theorem locate (hl : a.left ≤ p) (hr : p ≤ a.right) :
    ∃ u v, a.Neighbours u v ∧ u ≤ p ∧ p ≤ v := by
  classical
  let ls := a.knots.filter (· ≤ p)
  let rs := a.knots.filter (p ≤ ·)
  have l : ls.Nonempty := ⟨a.left,Finset.mem_filter.mpr ⟨a.first,hl⟩⟩
  have r : rs.Nonempty := ⟨a.right,Finset.mem_filter.mpr ⟨a.final,hr⟩⟩
  have f := Finset.mem_filter.mp (ls.max'_mem l)
  have t := Finset.mem_filter.mp (rs.min'_mem r)
  refine ⟨_,_,⟨f.1,t.1,f.2.trans t.2,?_⟩,f.2,t.2⟩
  intro s hs
  rcases le_total s p with h|h
  · exact Or.inl (Finset.le_max' ls s (Finset.mem_filter.mpr ⟨hs,h⟩))
  · exact Or.inr (Finset.min'_le rs s (Finset.mem_filter.mpr ⟨hs,h⟩))

theorem interpolate {t : ℝ} (h : a.Neighbours u v)
    (e : p = mix t u v) (hp : u ≤ p) (hq : p ≤ v) :
    mix t (a.B u) (a.B v) = a.B p := by
  unfold mix B
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rcases h.2.2.2 s hs with g|g
  · simp only [hinge,max_eq_right (sub_nonneg.mpr g),
      max_eq_right (sub_nonneg.mpr (g.trans h.2.2.1)),
      max_eq_right (sub_nonneg.mpr (g.trans hp))]
    rw [e,mix]
    ring
  · simp only [hinge,max_eq_left (sub_nonpos.mpr g),
      max_eq_left (sub_nonpos.mpr (h.2.2.1.trans g)),
      max_eq_left (sub_nonpos.mpr (hq.trans g)),mul_zero,add_zero]

theorem weights (hp : u ≤ p) (hq : p ≤ v) :
    ∃ t ∈ Icc (0:ℝ) 1, p = mix t u v := by
  rcases (hp.trans hq).eq_or_lt with e|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [mix,le_antisymm hq (e.ge.trans hp)]⟩
  have b := sub_pos.mpr h
  exact ⟨(v-p)/(v-u),
    ⟨div_nonneg (sub_nonneg.mpr hq) b.le,(div_le_one b).mpr (by linarith only [hp])⟩,
    by unfold mix;field_simp;ring⟩

def atKnot (D E : Samples) (x c G u p : ℝ) : Prop :=
  ∃ v w, (1-u)*G ≤ v ∧ p*G ≤ w ∧ stencil D E x c v w (a.B p)

theorem certified (base : baseline D E) (hx : D.atMost x c) (hg : 0 ≤ G)
    (hu : u ∈ a.knots) (hp : p ∈ a.knots) (h : a.atKnot D E x c G u p) :
    test D E x c G u p (a.B p) := by
  obtain ⟨v,w,hv,hw,pay⟩ := h
  exact pay.tested base hx (a.B_nn _) hg ((a.span _ hu).2.trans_lt a.last)
    (a.pos.trans_le (a.span _ hp).1) hv hw

def Node (L : ℕ) (D E : Samples) (x c : ℝ) : Prop :=
  ∃ G : ℝ, 0 ≤ G ∧ (G = 1 ∨ guard L a.left x G) ∧
    ∀ u v, a.Neighbours u v → a.atKnot D E x c G u u ∧ a.atKnot D E x c G u v

theorem permit (base : baseline D E)
    (h : ∀ ⦃x c : ℝ⦄, D.atMost x c → 0 < x → a.Node L D E x c)
    (hl : a.left ≤ p) (hr : p ≤ a.right) :
    legal L D E p (a.B p) := by
  intro x c hx hy
  obtain ⟨G,hg,guarded,cert⟩ := h hx ((sub_pos.mpr (hr.trans_lt a.last)).trans_le hy)
  have g : guard L p x G := by
    rcases guarded with rfl|f
    · exact at_one L hy
    exact f.expand le_rfl le_rfl hl
  obtain ⟨u,v,pair,f,t⟩ := a.locate hl hr
  obtain ⟨z,hz,ez⟩ := weights f t
  obtain ⟨A,B⟩ := cert u v pair
  have le := a.certified base hx hg pair.1 pair.1 A
  have ri := a.certified base hx hg pair.1 pair.2.1 B
  have b := (a.span u pair.1).2.trans_lt a.last
  have m := interpolate_test le ri hz ez (a.interpolate pair ez f t).le b.le
  have k := lower_coefficient hx m b (a.pos.le.trans hl) (hr.trans a.last.le) f
  exact ⟨G,g.2,fun l t _ => k.holds l t⟩

end
end Prophet58.Margin.Menu
