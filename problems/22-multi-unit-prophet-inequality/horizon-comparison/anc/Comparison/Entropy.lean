import Comparison.Jump
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Fix a lower bound z for the state after passing. If z is at least one
and d is the reciprocal of the original pass budget, the inverse
feedback value is exp(H(d)) z^(1-d), where H is binary entropy.
This function of d is concave up to d = 1/(1+z).
-/
namespace Prophet58.Support.Reverse
open Set Real
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4800

def power (z d : ℝ) := (1-d)*(log z - log (1-d))-d*log d
def inverse (z d : ℝ) := exp (power z d)
def rate (z d : ℝ) := log (1-d)-log z-log d
def velocity (z d : ℝ) := inverse z d * rate z d
def change (z d : ℝ) := inverse z d * ((rate z d)^2-1/(d*(1-d)))

variable {z d r a b : ℝ}

theorem log_sq (g : 1 ≤ r) : (log r)^2 ≤ r := by
  have hp : 0 < r := by linarith only [g]
  have x := Real.log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr hp))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hp.le] at x
  have e : log r ≤ √r := by
    linarith only [x,sq_nonneg (√(√r)-2),sq_sqrt (sqrt_nonneg r)]
  exact (sq_le_sq₀ (Real.log_nonneg g) (sqrt_nonneg r)).mpr e |>.trans_eq (sq_sqrt hp.le)

theorem pos (a : 1 ≤ z) (h : d ∈ Ioc (0:ℝ) (1/(1+z))) :
    0 < d ∧ 0 < 1-d ∧ z*d ≤ 1-d := by
  have k := (le_div_iff₀ (by linarith only [a] : 0 < 1+z)).mp h.2
  have p := h.1
  exact ⟨p,by linarith only [k,p,mul_le_mul_of_nonneg_right a p.le],by linarith only [k]⟩

theorem cost (a : 1 ≤ z) (h : d ∈ Ioc (0:ℝ) (1/(1+z))) :
    change z d ≤ 0 := by
  obtain ⟨p,q,u⟩ := pos a h
  have w : 0 < z := zero_lt_one.trans_le a
  have r := log_sq ((one_le_div (mul_pos w p)).mpr u)
  rw [log_div q.ne' (mul_pos w p).ne',log_mul w.ne' p.ne',← sub_sub] at r
  have t : (1-d)/(z*d) ≤ 1/(d*(1-d)) := by
    rw [div_le_div_iff₀ (mul_pos w p) (mul_pos p q)]
    have y : (1-d)*(1-d) ≤ z :=
      (mul_le_of_le_one_right q.le (by linarith only [p])).trans (by linarith only [p,a])
    linarith only [mul_le_mul_of_nonneg_right y p.le]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (r.trans t))

theorem first (z : ℝ) (p : 0 < d) (q : 0 < 1-d) :
    HasDerivAt (inverse z) (velocity z d) d := by
  have i := hasDerivAt_id' d
  have k := i.const_sub (1:ℝ)
  have t : HasDerivAt (power z) (rate z d) d := by
    unfold power rate
    convert (k.mul ((k.log q.ne').const_sub (log z))).sub (i.mul (i.log p.ne')) using 1
    field_simp
  exact t.exp

theorem second (z : ℝ) (p : 0 < d) (q : 0 < 1-d) :
    HasDerivAt (velocity z) (change z d) d := by
  have i := hasDerivAt_id' d
  have k := i.const_sub (1:ℝ)
  have t : HasDerivAt (rate z) (-(1/(d*(1-d)))) d := by
    unfold rate
    convert ((k.log q.ne').sub_const (log z)).sub (i.log p.ne') using 1
    field_simp
    ring
  unfold velocity change
  convert (first z p q).mul t using 1
  unfold velocity
  ring

theorem concave (h : 1 ≤ z) : ConcaveOn ℝ (Ioc (0:ℝ) (1/(1+z))) (inverse z) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioc _ _) (f':=velocity z)
    (f'':=change z) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨p,q,_⟩ := pos h hx
    exact (first z p q).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨p,q,_⟩ := pos h (interior_subset hx)
    exact (first z p q).hasDerivWithinAt
  · intro x hx
    obtain ⟨p,q,_⟩ := pos h (interior_subset hx)
    exact (second z p q).hasDerivWithinAt
  exact fun _ hx => cost h (interior_subset hx)

theorem chord (h : 1 ≤ z) (la : a ∈ Ioc (0:ℝ) (1/(1+z)))
    (lb : b ∈ Ioc (0:ℝ) (1/(1+z))) (dt : 0 ≤ d) (du : d ≤ 1) :
    1+z - inverse z ((1-d)*a+d*b) ≤
      (1-d)*(1+z-inverse z a) + d*(1+z-inverse z b) := by
  have e := (concave h).2 la lb (sub_nonneg.mpr du) dt (sub_add_cancel _ _)
  simp only [smul_eq_mul] at e
  linarith only [e]

end
end Prophet58.Support.Reverse
