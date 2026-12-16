import Prophet58.AffineBase
import Mathlib.Tactic.LinearCombination

/-! Propagate one affine inequality from each child through the
same decision. A single tangent parameter works for all sample points
in the incoming column. -/
namespace Prophet58.Affine
noncomputable section
open Set

variable {D E : Samples} {p C w z d : ℝ} {M : ℕ}

def baseline (D E : Samples) :=
  ∀ ⦃x c : ℝ⦄, D.atMost x c → ∀ t : Line E, t.eval (x-1) ≤ c

/-- C is the charge per rejection, before multiplication by 1-p. -/
def legal (M : ℕ) (D E : Samples) (p C : ℝ) :=
  ∀ ⦃x c : ℝ⦄, D.atMost x c → 1-p ≤ x →
    ∃ G : ℝ, (∀ d ∈ Icc (0:ℝ) 1, 1-d^M-(1-d)*x ≤ (p+(1-p)*d)*G) ∧
      ∀ (l : Line D) (t : Line E), l.s ≤ t.s →
        mix p (l.eval (x-(1-p)*G)) (t.eval (x-1+p*G)) ≤ c+(1-p)*C

theorem within (hp : 0 ≤ p) (hu : p ≤ 1) {s t : ℝ}
    (a : 0 ≤ s) (b : s ≤ 1) (c : 0 ≤ t) (e : t ≤ 1) :
    0 ≤ mix p s t ∧ mix p s t ≤ 1 := by
  have f := mix_mono hp hu a c
  have g := mix_mono hp hu b e
  simp [mix] at f g
  exact ⟨f,g⟩

theorem no_crossing (h : baseline D E) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (l : Line D) (t : Line E) (ht : t.s ≤ l.s)
    (jump : 0 ≤ 1+z-w) :
    mix p (l.eval w) (t.eval z) ≤ value D (req p w z) := by
  let s := mix p l.s t.s
  let a := mix p l.a (t.a-t.s)
  have ran := within hp h1 l.lo l.hi t.lo t.hi
  have neg := mix_mono hp h1 l.base (sub_nonpos.mpr (t.base.trans t.lo))
  have ok : ∀ {x c}, D.atMost x c → s*x+a ≤ c := by
    intro x c hx
    have b := mix_mono hp h1 (l.valid hx) (h hx t)
    unfold s a mix
    unfold Line.eval mix at b
    linarith only [b]
  let r : Line D := ⟨s,a,ran.1,ran.2,by simpa [mix] using neg,ok⟩
  apply le_trans _ (r.below _)
  have n := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h1))
    (mul_nonneg (sub_nonneg.mpr ht) jump)
  dsimp only [r,Line.eval,s,a,req,mix]
  linarith only [n]

theorem tilt {s t : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hd : 0 ≤ d)
    (h : s ≤ t) :
    ∃ r, s ≤ r ∧ r ≤ t ∧ p*(r-s)=(1-p)*d*(t-r) := by
  have hn := mul_nonneg (sub_nonneg.mpr h1) hd
  have q := add_pos_of_pos_of_nonneg hp hn
  refine ⟨(p*s+(1-p)*d*t)/(p+(1-p)*d),?_,?_,?_⟩
  · rw [le_div_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_left h hn]
  · rw [div_le_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · field_simp
    ring

theorem crossing (h : legal M D E p C) (hp : 0 < p) (h1 : p ≤ 1)
    (hC : 0 ≤ C) (l : Line D) (t : Line E) (ht : l.s ≤ t.s)
    (hd : d ∈ Icc (0:ℝ) 1) (ew : z=d*w-d^M) :
    mix p (l.eval w) (t.eval z) ≤ value D (req p w z)+(1-p)*C := by
  obtain ⟨r,lr,tr,er⟩ := tilt hp h1 hd.1 ht
  have r₀ := l.lo.trans lr
  have r₁ := tr.trans t.hi
  have c₀ := sub_nonneg.mpr h1
  have c₁ := sub_nonneg.mpr tr
  let a := p*l.a+(1-p)*(t.a-C-r-(t.s-r)*d^M)
  have side : a ≤ -(1-p)*r := by
    have b := mul_nonpos_of_nonneg_of_nonpos hp.le l.base
    have k : t.a-C-(t.s-r)*d^M ≤ 0 := by
      exact (sub_nonpos.mpr ((sub_nonpos.mpr (t.base.trans hC)).trans
        (mul_nonneg c₁ (pow_nonneg hd.1 _))))
    unfold a
    linarith only [b,mul_nonpos_of_nonneg_of_nonpos c₀ k]
  have a₀ := side.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c₀) r₀)
  have ok : ∀ {x c}, D.atMost x c → r*x+a ≤ c := by
    intro x c hx
    rcases le_total x (1-p) with small|big
    · linarith only [side,mul_le_mul_of_nonneg_left small r₀,D.nn hx]
    obtain ⟨G,ge,pass⟩ := h hx big
    have v := mul_nonneg (mul_nonneg c₀ c₁) (sub_nonneg.mpr (ge d hd))
    have e : mix p (l.eval (x-(1-p)*G)) (t.eval (x-1+p*G)) - (1-p)*C - (r*x+a)
        = (1-p)*(t.s-r)*((p+(1-p)*d)*G-(1-d^M-(1-d)*x)) := by
      unfold mix Line.eval a
      linear_combination ((1-p)*G-x)*er
    linarith only [pass l t ht,v,e]
  let L : Line D := ⟨r,a,r₀,r₁,a₀,ok⟩
  refine le_trans (le_of_eq ?_) (add_le_add (L.below _) le_rfl)
  dsimp only [L,a,Line.eval,req,mix]
  rw [ew]
  linear_combination -w*er

theorem propagate (base : baseline D E) (h : legal M D E p C)
    (hp : 0 < p) (h1 : p < 1) (hC : 0 ≤ C) (jump : 0 ≤ 1+z-w)
    (hd : d ∈ Icc (0:ℝ) 1) (ew : z=d*w-d^M) :
    mix p (value D w) (value E z) ≤ value D (req p w z)+(1-p)*C := by
  apply lift_pair hp h1
  intro l t
  rcases le_total l.s t.s with ok|back
  · exact crossing h hp h1.le hC l t ok hd ew
  exact le_add_of_le_of_nonneg (no_crossing base hp.le h1.le l t back jump)
    (mul_nonneg (sub_nonneg.mpr h1.le) hC)

end
end Prophet58.Affine
