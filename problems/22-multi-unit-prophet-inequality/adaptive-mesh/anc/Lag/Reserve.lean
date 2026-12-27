import Lag.Mesh

/-! Two translates of the primitive of the squared jump.
The larger translation pays for interpolating the rejection child. -/
namespace Prophet58.Lag
noncomputable section
open Coin Bulk
set_option maxHeartbeats 750000

variable {m : ℕ} {x y w r : ℝ}

def shift (m : ℕ) (r x : ℝ) :=
  min r x + ((m:ℝ)+2)*integral m (max 0 (x-r))

theorem shift_zero (m : ℕ) (h : 0 ≤ r) : shift m r 0 = 0 := by
  rw [shift,min_eq_right h,max_eq_left (sub_nonpos.mpr h),integral_zero]
  ring

theorem shift_bound (h : 0 ≤ r) (a : x ≤ (m:ℝ)+2) :
    shift m r x ≤ r+((m:ℝ)+2)*area m 1 := by
  have u : max 0 (x-r) ≤ (m:ℝ)+2 := max_le (by positivity) ((sub_le_self _ h).trans a)
  have t := integral_mono (le_max_left _ _) u le_rfl
  rw [integral_full] at t
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left t (by positivity))

theorem shift_step (h : x ≤ y) (a : y ≤ w+r)
    (b : 0 ≤ w) (c : w ≤ (m:ℝ)+2) :
    (y-x)*(Lag.jump m w)^2 ≤ shift m r y - shift m r x := by
  let f (t : ℝ) := max 0 (t-r)
  have s : f x ≤ f y := max_le_max le_rfl (sub_le_sub_right h r)
  have t := integral_step (le_max_left 0 (x-r)) s
    (max_le b (by linarith only [a]) : f y ≤ w) c
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at t
  have e (v : ℝ) : v = min r v + f v := by
    unfold f
    rcases le_total r v with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonneg.mpr l)]
      ring
    rw [min_eq_right l,max_eq_left (sub_nonpos.mpr l),add_zero]
  have g : Lag.jump m w ^ 2 ≤ 1 :=
    pow_le_one₀ (Pair.jump b c) (jump_le b c)
  have v := mul_le_of_le_one_right (sub_nonneg.mpr (min_le_min (le_refl r) h)) g
  have u := congrArg (fun z : ℝ => z*(Lag.jump m w)^2)
    (show y-x = min r y-min r x + (f y-f x) by linarith only [e x,e y])
  dsimp only at u
  unfold Lag.jump at u v ⊢
  unfold shift
  dsimp only [f] at u t
  linarith only [t,v,u]

namespace Mesh
variable (G : Mesh m) {i j : ℕ}

def reserve (y : ℝ) :=
  (1-G.q)*shift m G.q y + G.q^2/4*shift m (1+2*G.q) y

def rate (i j : ℕ) :=
  (1-G.q)*G.g i^2 + G.q^2/4*G.g j^2

theorem zero_reserve : G.reserve 0 = 0 := by
  have hp := G.hp
  rw [reserve,shift_zero m hp.le,shift_zero m (by positivity)]
  ring

theorem transition_bound (h : x ≤ y) (e : y ≤ G.x (i+1)) (t : G.z i ≤ G.x (j+1)) :
    (y-x)*G.rate i j ≤ G.reserve y-G.reserve x := by
  have a := shift_step h (e.trans (G.slope_bound _)) (G.range i).1 (G.range i).2.le
  have u := G.pos i
  rw [G.gap] at u
  have k : y ≤ G.x j+(1+2*G.q) := by
    linarith only [e,G.slope_bound i,G.slope_bound j,u,t]
  have b := shift_step h k (G.range j).1 (G.range j).2.le
  unfold rate reserve g
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr G.hu.le),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ G.q^2/4)]

def factor (q : ℝ) := 1-q+q^2/4

theorem ceiling (hx : x ≤ (m:ℝ)+2) :
    G.reserve x+G.q^2/4 ≤ factor G.q*(((m:ℝ)+2)*area m 1)+G.q := by
  have a := shift_bound G.hp.le hx
  have hp := G.hp
  have b := shift_bound (by positivity : 0 ≤ 1+2*G.q) hx
  have r := sub_nonneg.mpr G.hu.le
  unfold reserve factor
  linarith only [mul_le_mul_of_nonneg_left a r,
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ G.q^2/4),
    mul_nonneg r (sq_nonneg G.q)]

end Mesh
end
end Prophet58.Lag
