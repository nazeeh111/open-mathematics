import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Discrete localization for a quadratic limit of signed differences.
    The lemmas are stated for arbitrary real arrays indexed by integers.
    The estimates for the prophet model are separate analytic inputs. -/

namespace Nearby
noncomputable section
open Filter Topology

set_option maxHeartbeats 650000

/-- First forward difference in the offset argument. -/
def diff (u : ℕ → ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ := u n (j+1) - u n j

def poly (b c e : ℝ) (j : ℤ) : ℝ := b*j^2 - c*j + e

variable {b c e : ℝ} {u : ℕ → ℤ → ℝ}

/-- Convergence at zero and of all forward differences suffices at
    every fixed positive and negative integer. -/
theorem from_diff (f : ℤ → ℝ)
    (start : Tendsto (fun n => u n 0) atTop (𝓝 (f 0)))
    (step : ∀ j : ℤ, Tendsto (fun n => diff u n j) atTop (𝓝 (f (j+1) - f j)))
    (j : ℤ) : Tendsto (fun n => u n j) atTop (𝓝 (f j)) := by
  induction j using Int.induction_on with
  | hz => exact start
  | hp i ih =>
    simpa only [diff, sub_add_cancel] using (step i).add ih
  | hn i ih =>
    simpa only [diff, sub_add_cancel, sub_sub_cancel] using ih.sub (step (-(i:ℤ)-1))

/-- Discrete Taylor expansion with constant limiting second difference. -/
theorem quadratic_limit
    (start : Tendsto (fun n => u n 0) atTop (𝓝 e))
    (first : Tendsto (fun n => diff u n 0) atTop (𝓝 (b-c)))
    (second : ∀ j : ℤ, Tendsto (fun n => diff (diff u) n j) atTop (𝓝 (2*b)))
    (j : ℤ) : Tendsto (fun n => u n j) atTop (𝓝 (poly b c e j)) := by
  apply from_diff (poly b c e) _ _ j
  · simpa [poly] using start
  intro i
  let f := fun z : ℤ => poly b c e (z+1) - poly b c e z
  apply from_diff (u := diff u) f _ _ i
  · simpa [f, poly] using first
  intro z
  rw [show f (z+1) - f z = 2*b by simp only [f, poly, Int.cast_add, Int.cast_one]; ring]
  exact second z

theorem divide_limit {p : ℝ} {v : ℕ → ℤ → ℝ}
    (hp : 0 < p) (vlim : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 p))
    (ulim : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (poly b c e j)))
    (j : ℤ) :
    Tendsto (fun n => u n j / v n j) atTop (𝓝 (poly b c e j / p)) :=
  (ulim j).div (vlim j) hp.ne'

/-- The cross term from the square identity, prior to time integration. -/
theorem square_identity (rate t speed density : ℝ) (pos : 0 < density) :
    (rate + t * (-density*speed))^2 / density =
    rate^2 / density - 2*t*rate*speed + t^2*density*speed^2 := by
  field_simp
  ring

/-- Product and endpoint enclosures in the calculation of the curvature. -/
theorem curvature_bound {i r g h μ : ℝ}
    (ilo : 14990/100000 < i) (ihi : i < 15078/100000)
    (gl : 216868/1000000*(1-55/100000) < g)
    (gu : g < 216869/1000000*(1+55/100000))
    (hl : 297592/1000000*(1-89/100000) < h)
    (hu : h < 297593/1000000*(1+89/100000))
    (ml : 1068/1000 < μ) (mu : μ < 1076/1000)
    (eq : r = μ*(h-g)) :
    626/10000 < i-r ∧ i-r < 65/1000 := by
  have h0 : 0 < h-g := by linarith only [hl,gu]
  constructor
  · linarith only [ilo,eq,mul_lt_mul_of_pos_right mu h0,hu,gl]
  · linarith only [ihi,eq,mul_lt_mul_of_pos_right ml h0,hl,gu]

/-- The integral for the curvature with its approximation errors. -/
theorem integral_bound {i i₀ e₁ e₂ : ℝ}
    (lo : 15033/100000 < i₀) (hi : i₀ < 15035/100000)
    (delta : i = i₀ + e₁ + e₂)
    (rate : |e₁| ≤ 838/1000*(8/10)*(5/10000))
    (call : |e₂| ≤ 55/100000 * i₀) :
    14990/100000 < i ∧ i < 15078/100000 := by
  rw [abs_le] at rate call
  constructor <;> linarith only [lo,hi,delta,rate.1,rate.2,call.1,call.2]

/-- Comparing the change under the fixed law with the change when the
    intensity is held fixed instead. The same denominator is positive. -/
theorem ordering {b c p diag moment i : ℝ}
    (upper : b < 65/1000) (pos : 0 < p) (il : i < 15078/100000)
    (ml : 8/100 < moment) (dl : 70/1000 < diag)
    (du : diag ≤ i + c - 2*moment) :
    (b-c)/p < (diag-c)/p ∧ (diag-c)/p < 0 := by
  exact ⟨(div_lt_div_iff_of_pos_right pos).mpr (by linarith only [dl,upper]),
    div_neg_of_neg_of_pos (by linarith only [il,ml,du]) pos⟩

structure Bounds (b c e : ℝ) : Prop where
  lower : 626/10000 < b
  upper : b < 65/1000
  left : 3257/10000 < c
  right : c < 3258/10000
  small : 0 ≤ e
  bound : e ≤ 1/1000

/-- The additive term when the credit is put on one rare atom. -/
theorem ordinary {β h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 22/100)
    (bl : 8371400888/10000000000 ≤ β) (bu : β ≤ 8371400896/10000000000)
    (lo : 626/10000 < b) (hi : b < 65/1000) :
    Bounds b (2*(1-β)) (β*h/300) := by
  have hb : 0 ≤ β := by linarith only [bl]
  refine ⟨lo,hi,?_,?_,by positivity,?_⟩
  · linarith only [bu]
  · linarith only [bl]
  linarith only [mul_le_mul bu hu hl (by norm_num)]

namespace Bounds
variable (h : Bounds b c e)
include h

theorem pure : Bounds b c 0 :=
  ⟨h.lower,h.upper,h.left,h.right,le_rfl,by norm_num⟩

theorem negative {j : ℤ} (a : 1 ≤ j) (z : j ≤ 5) : poly b c e j < 0 := by
  have u : (1:ℝ) ≤ j := by exact_mod_cast a
  have v : (j:ℝ) ≤ 5 := by exact_mod_cast z
  have pos : 0 ≤ (j:ℝ) := by linarith only [u]
  unfold poly
  linarith only [mul_le_mul_of_nonneg_right h.upper.le (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_right h.left.le pos, h.bound, v,
    mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem outside {j : ℤ} (a : j < 0 ∨ 6 ≤ j) :
    poly b c e 0 < poly b c e j := by
  simp only [poly, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_self, zero_add]
  have hb : 0 < b := by linarith only [h.lower]
  rcases a with u|u
  · have p : (j:ℝ) < 0 := by exact_mod_cast u
    linarith only [mul_nonneg hb.le (sq_nonneg (j:ℝ)),
      mul_neg_of_pos_of_neg (show 0 < c by linarith only [h.left]) p]
  have p : (6:ℝ) ≤ j := by exact_mod_cast u
  have z : 0 < b*j-c := by
    linarith only [mul_le_mul_of_nonneg_left p hb.le,h.lower,h.right]
  linarith only [mul_pos z (show 0 < (j:ℝ) by linarith only [p])]

theorem unique {j : ℤ} (a : j ≠ 3) : poly b c e 3 < poly b c e j := by
  have hb : 0 < b := by linarith only [h.lower]
  have prod : 0 < ((j:ℝ)-3)*(b*((j:ℝ)+3)-c) := by
    rcases (show j ≤ 2 ∨ 4 ≤ j by omega) with lo|hi
    · have p : (j:ℝ) ≤ 2 := by exact_mod_cast lo
      apply mul_pos_of_neg_of_neg (by linarith only [p])
      linarith only [mul_le_mul_of_nonneg_left p hb.le,h.left,h.upper]
    have p : (4:ℝ) ≤ j := by exact_mod_cast hi
    apply mul_pos (by linarith only [p])
    linarith only [mul_le_mul_of_nonneg_left p hb.le,h.right,h.lower]
  simp only [poly, Int.cast_ofNat]
  linarith only [prod]

end Bounds

def Verdict (f : ℤ → ℝ) (j : ℤ) : Prop :=
  (f j < 0 ↔ 1 ≤ j ∧ j ≤ 5) ∧ (j ≠ 3 → f 3 < f j) ∧
  ((j < 0 ∨ 6 ≤ j) → f 0 < f j)

theorem crossing {p : ℝ} (hp : 0 < p) (h : Bounds b c e)
    (lim : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (poly b c e j / p)))
    (nonneg : ∀ᶠ n in atTop, 0 ≤ u n 0)
    (localize : ∃ a : ℕ, ∀ᶠ n in atTop, ∀ j : ℤ, j < -(a:ℤ) ∨ (a:ℤ) < j → u n 0 < u n j) :
    ∀ᶠ n in atTop, ∀ j, Verdict (u n) j := by
  obtain ⟨a,ha⟩ := localize
  have each (j : ℤ) : ∀ᶠ n in atTop, Verdict (u n) j := by
    have iii : ∀ᶠ n in atTop, j ≠ 3 → u n 3 < u n j := by
      by_cases e : j = 3
      · exact Eventually.of_forall fun _ hj => False.elim (hj e)
      exact ((lim 3).eventually_lt (lim j) (div_lt_div_of_pos_right (h.unique e) hp)).mono
        (fun _ x _ => x)
    by_cases inside : 1 ≤ j ∧ j ≤ 5
    · have below := (tendsto_order.mp (lim j)).2 0
        (div_neg_of_neg_of_pos (h.negative inside.1 inside.2) hp)
      filter_upwards [iii,below] with n h3 hn
      exact ⟨iff_of_true hn inside,h3,fun z => by omega⟩
    by_cases zero : j = 0
    · subst j
      filter_upwards [iii,nonneg] with n h3 hn
      exact ⟨iff_of_false (not_lt.mpr hn) inside,h3,fun z => by omega⟩
    have out : j < 0 ∨ 6 ≤ j := by omega
    have above := (lim 0).eventually_lt (lim j) (div_lt_div_of_pos_right (h.outside out) hp)
    filter_upwards [iii,nonneg,above] with n h3 hn hi
    exact ⟨iff_of_false (not_lt.mpr (hn.trans hi.le)) inside,h3,fun _ => hi⟩
  have onSet : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (-(a:ℤ)-5) ((a:ℤ)+5), Verdict (u n) j :=
    (eventually_all_finset _).mpr fun j _ => each j
  filter_upwards [onSet,ha,nonneg,each 0] with n hs large h0 atZero
  intro j
  by_cases hmem : j ∈ Finset.Icc (-(a:ℤ)-5) ((a:ℤ)+5)
  · exact hs j hmem
  rw [Finset.mem_Icc] at hmem
  have hi := large j (by omega)
  exact ⟨iff_of_false (not_lt.mpr (h0.trans hi.le)) (by omega),
    fun _ => (atZero.2.1 (by decide)).trans hi,fun _ => hi⟩


/-- Limiting polynomial when the optimizing horizon is shifted by three. -/
def shift (b c e : ℝ) (j : ℤ) : ℝ := b*((j:ℝ)-3)^2 - c*j + e

theorem translate (j : ℤ) :
    poly b c e (j-3) - 3*c = shift b c e j := by
  simp only [poly,shift,Int.cast_sub,Int.cast_ofNat]
  ring

theorem shift_min {j : ℤ} (h : Bounds b c e) (ne : j ≠ 6) :
    shift b c e 6 < shift b c e j := by
  rw [← translate, ← translate]
  exact sub_lt_sub_right (h.unique (show j-3 ≠ 3 by omega)) _

theorem shift_inside {j : ℤ} (h : Bounds b c e) (a : 1 ≤ j) (z : j ≤ 10) :
    shift b c e j < 0 := by
  have u : (1:ℝ) ≤ j := by exact_mod_cast a
  have v : (j:ℝ) ≤ 10 := by exact_mod_cast z
  have pos : 0 ≤ (j:ℝ) := by linarith only [u]
  unfold shift
  linarith only [mul_le_mul_of_nonneg_right h.upper.le (sq_nonneg ((j:ℝ)-3)),
    mul_le_mul_of_nonneg_right h.left.le pos,h.bound,u,v,
    mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem shift_outside {j : ℤ} (h : Bounds b c e) (a : j ≤ 0 ∨ 11 ≤ j) :
    0 < shift b c e j := by
  have hb : 0 < b := by linarith only [h.lower]
  unfold shift
  rcases a with lo|hi
  · have p : (j:ℝ) ≤ 0 := by exact_mod_cast lo
    have ps : 0 < ((j:ℝ)-3)^2 := sq_pos_of_ne_zero (by linarith only [p])
    have hc : 0 ≤ c := by linarith only [h.left]
    linarith only [mul_pos hb ps, mul_nonpos_of_nonneg_of_nonpos hc p,h.small]
  have p : (11:ℝ) ≤ j := by exact_mod_cast hi
  have pj : 0 ≤ (j:ℝ) := by linarith only [p]
  linarith only [h.small,p,sq_nonneg ((j:ℝ)-11),
    mul_le_mul_of_nonneg_right h.lower.le (sq_nonneg ((j:ℝ)-3)),
    mul_le_mul_of_nonneg_right h.right.le pj]

def Ten (f : ℤ → ℝ) (j : ℤ) : Prop :=
  (f j < 0 ↔ 1 ≤ j ∧ j ≤ 10) ∧
  ((j ≤ 0 ∨ 11 ≤ j) → 0 < f j) ∧ (j ≠ 6 → f 6 < f j)

/-- Any array with the shifted limits and bounded nonpositive offsets
    has exactly the ten stated offsets, uniformly over all integers. -/
theorem ten (h : Bounds b c e)
    (lim : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (shift b c e j)))
    (localize : ∃ a : ℕ, ∀ᶠ n in atTop, ∀ j : ℤ, u n j ≤ 0 → -(a:ℤ) ≤ j ∧ j ≤ (a:ℤ)) :
    ∀ᶠ n in atTop, ∀ j, Ten (u n) j := by
  obtain ⟨a,ha⟩ := localize
  have each (j : ℤ) : ∀ᶠ n in atTop, Ten (u n) j := by
    have small : ∀ᶠ n in atTop, j ≠ 6 → u n 6 < u n j := by
      by_cases e : j = 6
      · exact Eventually.of_forall fun _ hj => False.elim (hj e)
      exact ((lim 6).eventually_lt (lim j) (shift_min h e)).mono (fun _ x _ => x)
    by_cases inside : 1 ≤ j ∧ j ≤ 10
    · have low := (tendsto_order.mp (lim j)).2 0 (shift_inside h inside.1 inside.2)
      filter_upwards [small,low] with n h6 hn
      exact ⟨iff_of_true hn inside,fun z => by omega,h6⟩
    have high := (tendsto_order.mp (lim j)).1 0 (shift_outside h (by omega))
    filter_upwards [small,high] with n h6 hn
    exact ⟨iff_of_false (not_lt.mpr hn.le) inside,fun _ => hn,h6⟩
  have onSet : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc (-(a:ℤ)-10) ((a:ℤ)+10), Ten (u n) j :=
    (eventually_all_finset _).mpr fun j _ => each j
  filter_upwards [onSet,ha,each 6] with n hs large atSix
  intro j
  by_cases hm : j ∈ Finset.Icc (-(a:ℤ)-10) ((a:ℤ)+10)
  · exact hs j hm
  rw [Finset.mem_Icc] at hm
  have pos : 0 < u n j := by
    by_contra! bad
    have := large j bad
    omega
  exact ⟨iff_of_false (not_lt.mpr pos.le) (by omega),fun _ => pos,
    fun _ => lt_trans (atSix.1.mpr (by decide)) pos⟩

/-- If the values at one and three are on the indicated sides of
    the two bounds, each endpoint from eleven onward is positive. -/
theorem no_eleven (f : ℕ → ℝ) {a : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hm : 11 ≤ m) (left : f 1 ≤ 0) (lower : -16*a < f 3)
    (curv : ∀ j : ℕ, 1 ≤ j → j+2 ≤ m → 2*a ≤ f (j+2) - 2*f (j+1) + f j) :
    0 < f m := by
  have pair (j : ℕ) (hj : j+3 ≤ m) :
      ((j:ℝ)+2)*(j-8)*a < f (j+3) ∧
      (2*(j:ℝ)-7)*a < f (j+3)-f (j+2) := by
    induction j with
    | zero =>
      have d : 2*a ≤ f 3 - 2*f 2 + f 1 := curv 1 (by decide) (by omega)
      simp only [Nat.cast_zero]
      constructor <;> linarith only [d,lower,left]
    | succ j ih =>
      obtain ⟨val,der⟩ := ih (by omega)
      have step : 2*a ≤ f (j+4)-2*f (j+3)+f (j+2) := curv (j+2) (by omega) (by omega)
      simp only [Nat.cast_succ]
      constructor <;> linarith only [val,der,step]
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, m = j+3 := ⟨m-3,by omega⟩
  have jl : (8:ℝ) ≤ j := by exact_mod_cast (show 8 ≤ j by omega)
  have le : 0 ≤ ((j:ℝ)+2)*(j-8)*a :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr jl)) ha
  exact lt_of_le_of_lt le (pair j le_rfl).1

/-- The numerical separation 16 B > 3 C with slack at the third draw.
    The assumptions apply independently to every row of the array. -/
theorem eventually_excluded (f : ℕ → ℕ → ℝ) (m : ℕ → ℕ)
    (far : ∀ᶠ n in atTop, 11 ≤ m n)
    (first : ∀ᶠ n in atTop, f n 1 ≤ 0)
    (third : ∀ᶠ n in atTop, -(9774/10000) < f n 3)
    (second : ∀ᶠ n in atTop, ∀ j : ℕ, 1 ≤ j → j+2 ≤ m n →
       2*(626/10000) ≤ f n (j+2) - 2*f n (j+1) + f n j) :
    ∀ᶠ n in atTop, 0 < f n (m n) := by
  filter_upwards [far,first,third,second] with n hn h1 h3 h2
  exact no_eleven (f n) (a := 626/10000) (by norm_num) hn h1 (by linarith only [h3]) h2

end
end Nearby

#print axioms Nearby.from_diff
#print axioms Nearby.quadratic_limit
#print axioms Nearby.divide_limit
#print axioms Nearby.square_identity
#print axioms Nearby.curvature_bound
#print axioms Nearby.integral_bound
#print axioms Nearby.ordering
#print axioms Nearby.ordinary
#print axioms Nearby.Bounds.pure
#print axioms Nearby.Bounds.negative
#print axioms Nearby.Bounds.outside
#print axioms Nearby.Bounds.unique
#print axioms Nearby.crossing
#print axioms Nearby.translate
#print axioms Nearby.shift_min
#print axioms Nearby.shift_inside
#print axioms Nearby.shift_outside
#print axioms Nearby.ten
#print axioms Nearby.no_eleven
#print axioms Nearby.eventually_excluded
