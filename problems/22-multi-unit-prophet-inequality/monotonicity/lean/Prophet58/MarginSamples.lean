import Prophet58.AffineSingle

/-! Scalar tests for a finite set of upper samples. A bound may use
a chord, extrapolation with slope zero or one, or the global cap. -/
namespace Prophet58.Margin
noncomputable section
open Set Affine

structure Column where
  points : Finset (ℝ × ℝ)
  nonneg : ∀ z ∈ points, 0 ≤ z.2

namespace Column

def data (d : Column) : Samples where
  atMost x c := (x,c) ∈ d.points
  nn h := d.nonneg _ h

def upper (d : Column) (x c : ℝ) : Prop :=
  max x 0 ≤ c ∨
  (∃ z ∈ d.points, z.2 + max 0 (x-z.1) ≤ c) ∨
  (∃ u ∈ d.points, ∃ v ∈ d.points, ∃ t ∈ Icc (0:ℝ) 1,
    x = mix t u.1 v.1 ∧ mix t u.2 v.2 ≤ c)

variable {d e : Column} {x c : ℝ}

theorem sound (h : d.upper x c) (l : Line d.data) : l.eval x ≤ c := by
  rcases h with a | ⟨z,hz,g⟩ | ⟨u,hu,v,hv,t,ht,rfl,hc⟩
  · exact (l.bound _).trans a
  · have f : l.s*z.1 + l.a ≤ z.2 := l.valid hz
    have b : l.s*(x-z.1) ≤ max 0 (x-z.1) := by
      rcases le_total x z.1 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos l.lo (sub_nonpos.mpr h)).trans
          (le_max_left _ _)
      exact (mul_le_of_le_one_left (sub_nonneg.mpr h) l.hi).trans (le_max_right _ _)
    unfold Line.eval
    linarith only [f,g,b]
  · have a : l.eval u.1 ≤ u.2 := l.valid hu
    have b : l.eval v.1 ≤ v.2 := l.valid hv
    have g := (mix_mono ht.1 ht.2 a b).trans hc
    unfold mix Line.eval at g ⊢
    linarith only [g]

def previous (d e : Column) : Prop :=
  ∀ z ∈ d.points, e.upper (z.1-1) z.2

theorem base (h : d.previous e) : baseline d.data e.data := by
  intro x c hx l
  exact sound (h (x,c) hx) l

def chord (d e : Column) (x c v w C : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ w ∧
    ∃ r s, d.upper (x-v) r ∧ e.upper (x-1+w) s ∧ w*r + v*(s-C) ≤ (v+w)*c

theorem chord_sound {v w C : ℝ} (h : d.chord e x c v w C) :
    stencil d.data e.data x c v w C := by
  obtain ⟨hv,hw,r,s,u,t,cost⟩ := h
  intro l z
  exact (add_le_add (mul_le_mul_of_nonneg_left (sound u l) hw)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (sound t z) C) hv)).trans cost

end Column

/-- A scalar certificate for the jump. When L > 1 the second branch
is just a comparison of integer powers after clearing denominators. -/
def Jump (L : ℕ) (a x G : ℝ) : Prop :=
  G = 1 ∨ ∃ (n : ℕ) (u v : ℝ), L = n+1 ∧ 0 < u ∧ 0 ≤ v ∧
    ((n:ℝ)+1)*u = x-(1-a)*G ∧ (n:ℝ)*v = x-1+a*G ∧ u^(n+1) ≤ v^n

theorem jump_sound {L : ℕ} {a x G : ℝ} (hg : 0 ≤ G) (h : Jump L a x G) :
    G = 1 ∨ guard L a x G := by
  rcases h with h|⟨n,u,v,rfl,hu,hv,l,r,t⟩
  · exact Or.inl h
  exact Or.inr (origin n hg hu hv l r t)

end
end Prophet58.Margin
