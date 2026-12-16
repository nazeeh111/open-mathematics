import Prophet58.Knots
import Prophet58.Feedback

/-! A set of upper bounds specifies a convex function. Its defining
lines have slopes between zero and one and nonpositive intercepts.
No shape conditions are imposed on the supplied numbers. -/
namespace Prophet58.Affine
noncomputable section
open Set

structure Samples where
  atMost : ℝ → ℝ → Prop
  nn : ∀ {x c}, atMost x c → 0 ≤ c

structure Line (D : Samples) where
  s : ℝ
  a : ℝ
  lo : 0 ≤ s
  hi : s ≤ 1
  base : a ≤ 0
  valid : ∀ {x c}, D.atMost x c → s*x+a ≤ c

variable {D E : Samples} {x c : ℝ}

def Line.eval (l : Line D) (x : ℝ) : ℝ := l.s*x+l.a

def flat (D : Samples) : Line D :=
  ⟨0,0,le_rfl,zero_le_one,le_rfl,fun {_ _} h => by simpa using D.nn h⟩

def value (D : Samples) (x : ℝ) :=
  sSup (range (fun l : Line D => l.eval x))

theorem Line.bound (l : Line D) (x : ℝ) : l.eval x ≤ max x 0 := by
  unfold Line.eval
  rcases le_total x 0 with a|a
  · exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos l.lo a) l.base).trans
      (le_max_right _ _)
  have h := mul_le_mul_of_nonneg_right l.hi a
  exact (show l.s*x+l.a ≤ x by linarith only [l.base,h]).trans (le_max_left _ _)

theorem Line.below (l : Line D) (x : ℝ) : l.eval x ≤ value D x :=
  le_csSup (show BddAbove (range (fun z : Line D => z.eval x)) from
    ⟨max x 0,by rintro _ ⟨z,rfl⟩;exact z.bound x⟩) ⟨l,rfl⟩

theorem cap (h : ∀ l : Line D, l.eval x ≤ c) : value D x ≤ c :=
  csSup_le ⟨_,⟨flat D,rfl⟩⟩ (by rintro _ ⟨l,rfl⟩;exact h l)

theorem sample (h : D.atMost x c) : value D x ≤ c :=
  cap (fun l => l.valid h)

theorem positive (D : Samples) (x : ℝ) : 0 ≤ value D x := by
  simpa [flat,Line.eval] using (flat D).below x

theorem at_left (D : Samples) (hx : x ≤ 0) : value D x = 0 := by
  refine le_antisymm (cap ?_) (positive D x)
  intro l
  simpa [max_eq_right hx] using l.bound x

theorem convex (D : Samples) : ConvexOn ℝ univ (value D) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb eq
  simp only [smul_eq_mul]
  apply cap
  intro l
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left (l.below x) ha)
    (mul_le_mul_of_nonneg_left (l.below y) hb))
  unfold Line.eval
  rw [show b = 1-a by linarith only [eq]]
  ring

theorem lift_pair {y p z : ℝ} (hp : 0 < p) (h1 : p < 1)
    (h : ∀ l : Line D, ∀ u : Line E, mix p (l.eval x) (u.eval y) ≤ z) :
    mix p (value D x) (value E y) ≤ z := by
  have q := sub_pos.mpr h1
  have i (l : Line D) : mix p (l.eval x) (value E y) ≤ z := by
    unfold mix
    rw [add_comm,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ q]
    apply cap
    intro u
    rw [le_div_iff₀ q,mul_comm,le_sub_iff_add_le,add_comm]
    exact h l u
  unfold mix
  rw [← le_sub_iff_add_le,mul_comm,← le_div_iff₀ hp]
  apply cap
  intro l
  rw [le_div_iff₀ hp,mul_comm,le_sub_iff_add_le]
  exact i l

theorem shift (h : ∀ {x c}, D.atMost x c → ∀ u : Line E, u.eval (x-1) ≤ c) (y : ℝ) :
    value E (y-1) ≤ value D y := by
  apply cap
  intro u
  let l : Line D := ⟨u.s,u.a-u.s,u.lo,u.hi,sub_nonpos.mpr (u.base.trans u.lo),
    by
      intro x c hx
      have h₁ := h hx u
      unfold Line.eval at h₁
      linarith only [h₁]⟩
  refine le_trans (le_of_eq ?_) (l.below y)
  dsimp only [l,Line.eval]
  ring

end
end Prophet58.Affine
