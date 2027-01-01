import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite comparison of two quantile maps.

F is the distribution function at the midpoint of the parameter interval.
It is evaluated only at midpoint quantiles. The pointwise geometric mean
bound is the input from joint log-concavity. No derivative with respect
to the parameter is assumed. -/

namespace Slicing.Quantile

open Set Real
noncomputable section

private lemma slopes {f f' : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have mono : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact hn x (interior_subset hx)
  exact mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

private lemma mean_bound {u v g r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (geo : r ≤ g * √(u*v)) :
    r ≤ g * ((u+v)/2) := by
  have am : √(u*v) ≤ (u+v)/2 := by
    nlinarith only [sq_sqrt (mul_pos hu hv).le, sq_nonneg (u-v), hu, hv, sqrt_nonneg (u*v)]
  exact geo.trans (mul_le_mul_of_nonneg_left am hg)

/-- The local cost of two different derivatives. -/
theorem quadratic_cost {u v g r M : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (geo : r ≤ g * √(u*v))
    (bu : u ≤ M) (bv : v ≤ M) :
    r * (u-v)^2 ≤ 8*M^2 * (g*((u+v)/2) - r) := by
  have hm := hu.trans_le bu
  have am : √(u*v) ≤ (u+v)/2 := by
    nlinarith only [sq_sqrt (mul_pos hu hv).le, sq_nonneg (u-v), hu, hv, sqrt_nonneg (u*v)]
  have sl : (u-v)^2 ≤ 4*M*(u+v-2*√(u*v)) := by
    have m := mul_le_mul_of_nonneg_right (show u+v+2*√(u*v) ≤ 4*M by linarith)
      (show 0 ≤ u+v-2*√(u*v) by linarith)
    nlinarith only [m, sq_sqrt (mul_pos hu hv).le]
  have gr := geo.trans (mul_le_mul_of_nonneg_left (show √(u*v) ≤ M by linarith) hg)
  calc
    _ ≤ g*M * (4*M*(u+v-2*√(u*v))) := mul_le_mul gr sl (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left geo (sq_nonneg M)]

/-- A derivative lower bound consumes an equal fraction of the unit range. -/
private lemma available {f f' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Ioo (0:ℝ) 1, r ≤ f' x)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    f x - r*x ∈ Icc (0:ℝ) (1-r) := by
  have inc : MonotoneOn (fun t => f t - r*t) (Ioo 0 1) := by
    intro u hu v hv huv
    have sub : Icc u v ⊆ Ioo (0:ℝ) 1 := fun _ ht =>
      ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
    exact slopes (f' := fun t => f' t - r*1) huv
      (fun t ht => (hd t (sub ht)).sub ((hasDerivAt_id' t).const_mul r))
      (fun t ht => by linarith only [hm t (sub ht)])
  constructor
  · by_contra! bad
    let t := (x - f x/r)/2
    have ht : 0 < t := by
      dsimp [t]
      have h := (div_lt_iff₀ hr).mpr (show f x < x*r by linarith)
      linarith
    have ht' : t < x := by
      dsimp [t]
      linarith only [hx.1,div_nonneg (hb x hx).1 hr.le]
    have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht,ht'.trans hx.2⟩
    have he : r*t = (r*x-f x)/2 := by dsimp [t]; field_simp
    have h := inc hi hx ht'.le
    dsimp only at h
    linarith only [h, he, (hb t hi).1, bad]
  · by_contra! bad
    let t := (1+x+(1-f x)/r)/2
    have ht : x < t := by
      dsimp [t]
      linarith only [hx.2,div_nonneg (sub_nonneg.mpr (hb x hx).2) hr.le]
    have ht' : t < 1 := by
      dsimp [t]
      have h := (div_lt_iff₀ hr).mpr (show 1 - f x < (1-x)*r by linarith)
      linarith
    have hi : t ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans ht,ht'⟩
    have he : r*t = (r+r*x+1-f x)/2 := by dsimp [t]; field_simp; ring
    have h := inc hx hi ht.le
    dsimp only at h
    linarith only [h, he, (hb t hi).2, bad]

/-- An arbitrary pair of quantile maps on the open unit interval.
The mass ratio r is the geometric mean of the endpoint masses divided by
the midpoint mass. The derivative upper bounds are needed only on [a,b]. -/
theorem finite_displacement
    {Q R F p q g : ℝ → ℝ} {r M a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (hq : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt Q (p x) x)
    (hr' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt R (q x) x)
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (g x) ((Q x + R x)/2))
    (unit : ∀ x ∈ Ioo (0:ℝ) 1, F ((Q x + R x)/2) ∈ Icc (0:ℝ) 1)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < p x)
    (hn : ∀ x ∈ Ioo (0:ℝ) 1, 0 < q x)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ g x)
    (geo : ∀ x ∈ Ioo (0:ℝ) 1, r ≤ g x * √(p x * q x))
    (bounds : ∀ x ∈ Icc a b, p x ≤ M ∧ q x ≤ M) :
    r * ((Q b - R b) - (Q a - R a))^2 ≤ 8*M^2 * (1-r) * (b-a) := by
  let A := fun x => F ((Q x + R x)/2)
  let D := fun x => g x * ((p x + q x)/2)
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt A (D x) x := fun x hx =>
    (hf x hx).comp x (((hq x hx).add (hr' x hx)).div_const 2)
  have hm : ∀ x ∈ Ioo (0:ℝ) 1, r ≤ D x := fun x hx =>
    mean_bound (hp x hx) (hn x hx) (hg x hx) (geo x hx)
  have sub : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have h1 := (available hr hd hm unit (sub (left_mem_Icc.mpr hab.le))).1
  have h2 := (available hr hd hm unit (sub (right_mem_Icc.mpr hab.le))).2
  let L := (Q b - R b) - (Q a - R a)
  let d := b-a
  let W := fun x => 8*M^2*d^2*(A x-r*x) - (2*r*d*L)*(Q x-R x) + r*L^2*x
  let W' := fun x => 8*M^2*d^2*(D x-r*1) - (2*r*d*L)*(p x-q x) + r*L^2*1
  have deriv : ∀ x ∈ Icc a b, HasDerivAt W (W' x) x := by
    intro x hx
    have hi := sub hx
    exact ((((hd x hi).sub ((hasDerivAt_id' x).const_mul r)).const_mul (8*M^2*d^2)).sub
      (((hq x hi).sub (hr' x hi)).const_mul (2*r*d*L))).add
        ((hasDerivAt_id' x).const_mul (r*L^2))
  have nn : ∀ x ∈ Icc a b, 0 ≤ W' x := by
    intro x hx
    have hi := sub hx
    have c : r * (p x - q x)^2 ≤ 8*M^2 * (D x-r) :=
      quadratic_cost (hp x hi) (hn x hi) (hg x hi) (geo x hi)
        (bounds x hx).1 (bounds x hx).2
    dsimp only [W']
    linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg d),
      mul_nonneg hr.le (sq_nonneg (d*(p x-q x)-L))]
  have step := slopes hab.le deriv nn
  have hgap : r * L^2 ≤ 8*M^2*(1-r)*d := by
    apply le_of_mul_le_mul_right _ (show 0 < d from sub_pos.mpr hab)
    have range := mul_le_mul_of_nonneg_left
      (show A b-r*b - (A a-r*a) ≤ 1-r by linarith only [h1,h2])
      (show 0 ≤ 8*M^2*d^2 by positivity)
    dsimp only [W,d,L] at step range ⊢
    linarith only [step,range]
  exact hgap

/-- The lower endpoint test, in a form insensitive to a small additive
error already absorbed by the positive lower quantile. -/
theorem endpoint_log_bound {F p : ℝ → ℝ} {a b c t : ℝ}
    (hab : a ≤ b) (ha : 0 < a+t)
    (hf : ∀ x ∈ Icc a b, 0 < F x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (p x) x)
    (h : ∀ x ∈ Icc a b, (x+t)*p x ≤ c*F x) :
    log (F b) - log (F a) ≤ c*(log (b+t) - log (a+t)) := by
  let G := fun x => c*log (x+t)-log (F x)
  let D := fun x => c*(1/(x+t))-p x/F x
  have hp (x) (hx : x ∈ Icc a b) : 0 < x+t := by linarith only [ha,hx.1]
  have dg : ∀ x ∈ Icc a b, HasDerivAt G (D x) x := fun x hx =>
    ((((hasDerivAt_id' x).add_const t).log (hp x hx).ne').const_mul c).sub
      ((hd x hx).log (hf x hx).ne')
  have nn : ∀ x ∈ Icc a b, 0 ≤ D x := by
    intro x hx
    have ht := hp x hx
    have hF := hf x hx
    dsimp only [D]
    field_simp
    linarith only [h x hx]
  have step := slopes hab dg nn
  dsimp only [G] at step
  linarith only [step]

theorem surviving_coefficient (m : ℝ) :
    (m^2 + m)/2 - m + 2*m - 2*(2*m)/3 = m^2/2 + m/6 := by ring

#print axioms quadratic_cost
#print axioms finite_displacement
#print axioms endpoint_log_bound
#print axioms surviving_coefficient

end
end Slicing.Quantile
