import Prophet58.BulkClock
import Prophet58.HeatSkew

/-! Two nonnegative profiles, for the two signs of the third moment.
Both have total variation at most two on the unit interval. -/
namespace Prophet58.Skew
noncomputable section
open Set

def signed (c x : ℝ) := x*(2*c-1-3*c*(1-x))
def mass (c s x : ℝ) := x^2*(1+s*signed c x)
def ruler (c s x : ℝ) :=
  (1-c)*(x^2+x^3)+c*(x^2-2*s*x^3+(1+2*s)*x^4)

variable {c s x y : ℝ}

theorem signed_bound (hc : 0 < c) (hu : c ≤ 1) (h : x ∈ Icc (0:ℝ) 1) :
    |signed c x| ≤ 1 := by
  have q := Heat.skew hc hu hc.le hu h.1 h.2
  rw [max_self,abs_mul,abs_mul,abs_of_pos hc,abs_of_nonneg h.1] at q
  apply le_of_mul_le_mul_left _ hc
  rw [signed,abs_mul,abs_of_nonneg h.1,mul_one,← mul_assoc]
  exact q

theorem mass_pos (hc : 0 < c) (hu : c ≤ 1) (hs : s=1 ∨ s= -1)
    (h : x ∈ Icc (0:ℝ) 1) : 0 ≤ mass c s x := by
  apply mul_nonneg (sq_nonneg _)
  rcases hs with rfl|rfl <;> linarith only [(abs_le.mp (signed_bound hc hu h)).1,
    (abs_le.mp (signed_bound hc hu h)).2]

theorem riseA (hx : 0 ≤ x) (h : x ≤ y) :
    x^2-2*x^3+3*x^4 ≤ y^2-2*y^3+3*y^4 := by
  let f := fun z : ℝ => z^2-2*z^3+3*z^4
  have d (z : ℝ) : HasDerivAt f (2*z*(1-3*z+6*z^2)) z := by
    convert ((hasDerivAt_pow 2 z).sub ((hasDerivAt_pow 3 z).const_mul 2)).add
      ((hasDerivAt_pow 4 z).const_mul 3) using 1
    norm_num
    ring
  have a : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have p : 0 ≤ t := interior_subset ht
    rw [(d t).deriv]
    exact mul_nonneg (by positivity) (by linarith only [sq_nonneg (4*t-1)])
  exact a hx (hx.trans h) h

theorem riseB (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    x^2+2*x^3-2*x^4 ≤ y^2+2*y^3-2*y^4 := by
  let f := fun z : ℝ => z^2+2*z^3-2*z^4
  have d (z : ℝ) : HasDerivAt f (2*z*(1-z)*(1+4*z)) z := by
    convert ((hasDerivAt_pow 2 z).add ((hasDerivAt_pow 3 z).const_mul 2)).sub
      ((hasDerivAt_pow 4 z).const_mul 2) using 1
    norm_num
    ring
  have a : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have b : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    have p := b.1
    have q := sub_nonneg.mpr b.2
    rw [(d t).deriv]
    positivity
  exact a ⟨hx,h.trans hy⟩ ⟨hx.trans h,hy⟩ h

theorem variation (hc : 0 ≤ c) (hu : c ≤ 1) (hs : s=1 ∨ s= -1)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    |mass c s y-mass c s x| ≤ ruler c s y-ruler c s x := by
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) (sub_nonneg.mpr hu)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 3) (sub_nonneg.mpr hu)
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 4) hc
  have a := mul_le_mul_of_nonneg_left (riseA hx h) hc
  have d := mul_le_mul_of_nonneg_left (riseB hx h hy) hc
  rcases hs with rfl|rfl <;> rw [abs_le] <;> unfold mass ruler signed <;>
    constructor <;> linarith only [a,b,d,f,w]

theorem span (hc : 0 ≤ c) (hu : c ≤ 1) (hs : s=1 ∨ s= -1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {u v : ℝ} (huv : 0 ≤ u) (ht : v ≤ 1) (h1 : u ≤ x) (h2 : x ≤ v)
    (h3 : u ≤ y) (h4 : y ≤ v) :
    mass c s y - (ruler c s v-ruler c s u) ≤ mass c s x := by
  have mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ruler c s a ≤ ruler c s b :=
    sub_nonneg.mp ((abs_nonneg _).trans (variation hc hu hs ha hab hb))
  rcases le_total x y with h|h
  · linarith only [(abs_le.mp (variation hc hu hs hx.1 h hy.2)).2,
      mono huv h1 hx.2,mono hy.1 h4 ht]
  linarith only [(abs_le.mp (variation hc hu hs hy.1 h hx.2)).1,
    mono huv h3 hy.2,mono hx.1 h2 ht]

end
end Prophet58.Skew
