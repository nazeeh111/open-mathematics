import Prophet58.MomentFactorial
import Prophet58.EntropyCeiling

/-! Two positive Taylor sums give upper bounds on the geometric
ratios. An odd Taylor sum gives the required lower bound on the
exponential of the negative comparison level. -/
namespace Prophet58.Moment
noncomputable section
open Real

def horner (x : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + (x * (1/(j:ℝ))) * horner x (j+1) n

def rho (d x : ℝ) := x * horner (d*x) 2 6

def tiltL (d e : ℝ) := 27/10 + (1/2*e-3/10*d)
def tiltR (d e : ℝ) := 27/10 - e*e - 65/100*d
def target (d e : ℝ) :=
  15265/100000 + (1175/10000*e -
    15/1000*(e*e) - 1/10*(d*e) - 103/1000*(d*d))
def cube (d : ℝ) := d*(d*d)
def correction (d e : ℝ) :=
  (d*(d+e)+e*e)*(1/12) - cube (d+e)*(cube d+cube e)*(1/120)

def number (d e : ℝ) :=
  let a := correction d e
  1/2 - 2*a + (tiltL d e + tiltR d e - e*(1/2-a))*target d e

def derivH (x : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1/(j:ℝ)*horner x (j+1) n + (x*(1/(j:ℝ)))*derivH x (j+1) n

theorem deriv_horner (t : ℝ) (j n : ℕ) :
    HasDerivAt (fun x => horner x j n) (derivH t j n) t := by
  induction n generalizing j with
  | zero => simpa only [horner,derivH] using hasDerivAt_const t (1:ℝ)
  | succ n ih =>
    simp only [horner,derivH]
    simpa only [one_mul] using ((((hasDerivAt_id' t).mul_const (1/(j:ℝ))).mul
      (ih (j+1))).const_add 1)

set_option maxHeartbeats 1000000 in
theorem derivative_gap (t : ℝ) :
    horner (-t) 1 11 - derivH (-t) 1 11 = -(t^11)/39916800 := by
  norm_num [horner,derivH]
  ring

theorem under {x : ℝ} (hx : 0 ≤ x) : horner (-x) 1 11 ≤ exp (-x) := by
  have h : 0 ≤ 1-exp x*horner (-x) 1 11 := by
    refine Second.via_derivative (f := fun t => 1-exp t*horner (-t) 1 11)
      (g := fun t => exp t * (t^11/39916800)) (by norm_num [horner]) ?_
      (fun t ht => by positivity) hx
    intro t _
    have f := (deriv_horner (-t) 1 11).comp t (hasDerivAt_id' t).neg
    convert (((hasDerivAt_exp t).mul f).const_sub 1) using 1
    dsimp
    linear_combination (exp t)*derivative_gap t
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  linarith only [h]

theorem lower_series {x : ℝ} (hx : 0 ≤ x) (j n : ℕ) : 1 ≤ horner x j n := by
  induction n generalizing j with
  | zero => rw [horner]
  | succ n ih =>
    rw [horner]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (ih (j+1))))

theorem upper_series {d X : ℝ} (hd : 0 ≤ d) (hX : 0 ≤ X) :
    1+d*rho d X ≤ exp (d*X) := by
  refine le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg (mul_nonneg hd hX) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial,rho,horner]
  ring

theorem rho_lower {d X : ℝ} (hd : 0 ≤ d) (hX : 2 ≤ X) :
    2 ≤ rho d X := by
  have h : 0 ≤ X := by linarith only [hX]
  exact hX.trans (le_mul_of_one_le_right h (lower_series (mul_nonneg hd h) 2 6))

variable {d e : ℝ}

theorem tilts (_hd : 0 ≤ d) (he : 0 ≤ e) (du : d ≤ 1/2) (eu : e ≤ 1/2) :
    2 ≤ tiltL d e ∧ 2 ≤ tiltR d e := by
  unfold tiltL tiltR
  constructor
  · linarith only [du,he]
  · linarith only [du,mul_self_le_mul_self he eu]

theorem limits (hd : 0 ≤ d) (he : 0 ≤ e) (du : d ≤ 1/2) (eu : e ≤ 1/2) :
    0 < target d e ∧ target d e ≤ 1 ∧
      0 ≤ correction d e ∧ correction d e ≤ 1/16 := by
  have f := mul_self_le_mul_self hd du
  have g := mul_self_le_mul_self he eu
  have v := mul_le_mul du eu he (by norm_num)
  have b : (d+e)^3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [du,eu])
  have p := mul_le_of_le_one_left (sq_nonneg d) (by linarith only [du] : d ≤ 1)
  have q := mul_le_of_le_one_left (sq_nonneg e) (by linarith only [eu] : e ≤ 1)
  have u := mul_le_of_le_one_left (by positivity : 0 ≤ d^3+e^3) b
  unfold target correction cube
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [f,g,v,he]
  · linarith only [eu,sq_nonneg e,sq_nonneg d,mul_nonneg hd he]
  · linarith only [u,p,q,sq_nonneg d,sq_nonneg e,mul_nonneg hd he]
  · linarith only [f,g,v,show 0 ≤ (d+e)^3*(d^3+e^3) by positivity]

theorem signs (hd : 0 ≤ d) (he : 0 ≤ e) (du : d ≤ 1/2) (eu : e ≤ 1/2) :
    0 < tiltL d e + tiltR d e - e*(1/2-correction d e) ∧ 0 ≤ number d e := by
  obtain ⟨p,q⟩ := tilts hd he du eu
  obtain ⟨a,_,b,w⟩ := limits hd he du eu
  have g : 0 < tiltL d e + tiltR d e - e*(1/2-correction d e) := by
    linarith only [p,q,eu,mul_nonneg he b]
  refine ⟨g,?_⟩
  rw [number]
  linarith only [w,mul_pos g a]

end
end Prophet58.Moment
