import Prophet58.BulkEdge
import Mathlib.Tactic.LinearCombination

/-! A fourth-degree polynomial on the integer mesh. Its coefficients
are computed by a backwards recurrence. The last denominator is
chosen so that the remainder has the right sign even for a negative
off-diagonal coefficient. -/
namespace Prophet58.Moment
noncomputable section
open Real

def diag (d h r v b i : ℝ) := r + (i+1)*d*b + i*h*v

def link (d h r v b i t : ℝ) :=
  diag d h r v b i + (i+1)*(1-(i+1)*d*h)*b*v/t

structure Chain (d h r v b : ℝ) where
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  pos0 : 0 < t0
  pos1 : 0 < t1
  pos2 : 0 < t2
  pos3 : 0 < t3
  eq0 : t0 = link d h r v b 0 t1
  eq1 : t1 = link d h r v b 1 t2
  eq2 : t2 = link d h r v b 2 t3
  eq3 : t3 = link d h r v b 3 2

def basis (d y : ℝ) := (y-d)*(y-2*d)*(y-3*d)*(y-4*d)

def evaluate (d c₀ c₁ c₂ c₃ c₄ y : ℝ) :=
  c₀+(y-d)*(c₁+(y-2*d)*(c₂+(y-3*d)*(c₃+(y-4*d)*c₄)))

def eqn (d h r v b i x y : ℝ) :=
  diag d h r v b i*x-(i+1)*(1-(i+1)*d*h)*v*y

set_option maxHeartbeats 1600000 in
theorem expand (d h r v b y c₀ c₁ c₂ c₃ c₄ : ℝ) :
    let P := evaluate d c₀ c₁ c₂ c₃ c₄
    (d*(r+b*y)+v*(1-h*y))*P y-v*(1-h*y)*P (y+d) =
      d*(eqn d h r v b 0 c₀ c₁+
       (b*c₀+eqn d h r v b 1 c₁ c₂)*(y-d)+
       (b*c₁+eqn d h r v b 2 c₂ c₃)*(y-d)*(y-2*d)+
       (b*c₂+eqn d h r v b 3 c₃ c₄)*(y-d)*(y-2*d)*(y-3*d)+
       (b*c₃+2*c₄)*basis d y+c₄*(r+b*y+4*h*v-2)*basis d y) := by
  dsimp only
  unfold eqn diag evaluate basis
  ring

variable {d e h r v b y : ℝ}

theorem balance (i x t u : ℝ) (et : t=link d h r v b i u) :
    eqn d h r v b i x (-b*x/u) = t*x := by
  rw [et,eqn,link]
  ring

theorem basis_nn (hd : 0 ≤ d) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ basis d (j*d) := by
  unfold basis
  by_cases l : 5 ≤ j
  · have w : (5:ℝ) ≤ j := by exact_mod_cast l
    have t := mul_le_mul_of_nonneg_right w hd
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [t,hd]) (by linarith only [t,hd])) (by linarith only [t,hd]))
      (by linarith only [t,hd])
  have u : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> norm_num

theorem last (hd : 0 ≤ d) (hh : 0 < h) (sum : d+e=h)
    (hv : 1 ≤ v) (hr : 2 ≤ r) (hy : 0 ≤ y) (hw : h*y ≤ 1) :
    0 ≤ r+(v-e*r)*y+4*h*v-2 := by
  have vr : 0 < v := by linarith only [hv]
  by_cases q : 0 ≤ v-e*r
  · linarith only [mul_nonneg q hy,hr,mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hh) vr]
  have f : 1 ≤ h*(r+(v-e*r)*y) := by
    have w := mul_le_mul_of_nonpos_left hw (le_of_not_ge q)
    have j := mul_nonneg hd (by linarith only [hr] : 0 ≤ r)
    rw [← sum] at w ⊢
    linarith only [w,j,hv]
  apply nonneg_of_mul_nonneg_left _ hh
  linarith only [f,sq_nonneg (2*h-1),mul_le_mul_of_nonneg_left hv (sq_nonneg h),hh]

namespace Chain
variable (T : Chain d h r v b)

def c₀ := 1/T.t0
def c₁ := -b*T.c₀/T.t1
def c₂ := -b*T.c₁/T.t2
def c₃ := -b*T.c₂/T.t3
def c₄ := -b*T.c₃/2

def poly := evaluate d T.c₀ T.c₁ T.c₂ T.c₃ T.c₄

theorem at_start : T.poly d = 1/T.t0 := by simp [poly,evaluate,c₀]

theorem coef_pos : 0 ≤ T.c₄ := by
  have p := T.pos0
  have q := T.pos1
  have t := T.pos2
  have w := T.pos3
  unfold c₄ c₃ c₂ c₁ c₀
  rw [show -b*(-b*(-b*(-b*(1/T.t0)/T.t1)/T.t2)/T.t3)/2 =
    b^4/(2*T.t0*T.t1*T.t2*T.t3) by field_simp;ring]
  positivity

theorem identity (y : ℝ) :
    (d*(r+b*y)+v*(1-h*y))*T.poly y-v*(1-h*y)*T.poly (y+d) =
      d*(1+T.c₄*(r+b*y+4*h*v-2)*basis d y) := by
  have a : eqn d h r v b 0 T.c₀ T.c₁ = 1 := by
    rw [c₁,balance 0 _ _ _ T.eq0,c₀,mul_one_div,div_self T.pos0.ne']
  have f : b*T.c₀+eqn d h r v b 1 T.c₁ T.c₂ = 0 := by
    rw [c₂,balance 1 _ _ _ T.eq1,c₁]
    have hp := T.pos1
    field_simp
    ring
  have g : b*T.c₁+eqn d h r v b 2 T.c₂ T.c₃ = 0 := by
    rw [c₃,balance 2 _ _ _ T.eq2,c₂]
    have hp := T.pos2
    field_simp
    ring
  have u : b*T.c₂+eqn d h r v b 3 T.c₃ T.c₄ = 0 := by
    rw [c₄,balance 3 _ _ 2 T.eq3,c₃]
    have hp := T.pos3
    field_simp
    ring
  have w : b*T.c₃+2*T.c₄ = 0 := by rw [c₄];ring
  rw [poly,expand]
  simp only [a,f,g,u,w,zero_mul,add_zero]

theorem step (T : Chain d h r v (v-e*r)) (hd : 0 ≤ d) (hh : 0 < h)
    (sum : d+e=h) (hv : 1 ≤ v) (hr : 2 ≤ r)
    (hy : 0 ≤ y) (hw : h*y ≤ 1) (hj : 0 ≤ basis d y) :
    d ≤ (v+d*r)*(1-e*y)*T.poly y-v*(1-h*y)*T.poly (y+d) := by
  have e1 : (v+d*r)*(1-e*y)=d*(r+(v-e*r)*y)+v*(1-h*y) := by rw [← sum];ring
  rw [e1,T.identity]
  exact le_mul_of_one_le_right hd (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg T.coef_pos (last hd hh sum hv hr hy hw)) hj))

end Chain
end
end Prophet58.Moment
