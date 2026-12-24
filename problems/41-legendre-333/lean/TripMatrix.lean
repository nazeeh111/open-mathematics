import TripRing
import Mathlib.Tactic.LinearCombination

/-! The two by two Hermitian matrix for a putative exceptional alignment. -/
namespace Legendre.Trip
open Eis
noncomputable section
set_option maxHeartbeats 1600000

def powR (x : R) : R := x * adj x
def diag (x z : R) := powR x + 4*powR z - 167
def side (x y z t : R) := x * adj y + 4*z * adj t

@[simp] theorem pow_conj (x : R) : adj (powR x) = powR x := by
  simp [powR, mul_comm]
@[simp] theorem pow_adj (x : R) : powR (adj x) = powR x := by
  simp [powR, mul_comm]
@[simp] theorem pow_neg (x : R) : powR (-x) = powR x := by simp [powR]
@[simp] theorem diag_conj (x z : R) : adj (diag x z) = diag x z := by
  simp [diag,map_ofNat]

structure MatrixInput (x y z t : R) : Prop where
  det : x*t-y*z=0
  budget : powR x + powR y + 4*(powR z+powR t) = 334

theorem pow_double (W Z : R) :
    powR (adj (W+Z)) + powR (W-Z) = 2*(powR W+powR Z) := by
  rw [pow_adj]
  simp only [powR,map_add,map_sub]
  ring

theorem pow_coeff (x : R) : ((powR x) 0).re = en x := val_en x

theorem sign_en {W Z U V : R} (h : powR W+powR Z + 2*(powR U+powR V) = 167) :
    en W+en Z + 2*(en U+en V) = 167 := by
  have u := congrArg (fun x : R => (x 0).re) h
  simpa [coeff_add,pow_coeff] using u

theorem sign_total {W Z U V : R} (h : powR W+powR Z + 2*(powR U+powR V) = 167) :
    normE (total W)+normE (total Z)+2*(normE (total U)+normE (total V)) = 167 := by
  have u := congrArg (fun x : R => (total x).re) h
  dsimp only at u
  rw [map_add,map_add,map_mul,map_add, map_ofNat, map_ofNat] at u
  simp only [powR,map_mul,total_adj] at u
  have two (y : I) : ((2:I)*y).re = 2*y.re := by simp
  simpa only [add_re,two,num_re,sq_re] using u

section Matrix
variable {x y z t : R} (h : MatrixInput x y z t)
include h

theorem first_x :
    diag x z*x + side x y z t*y = 167*x := by
  have b := h.budget
  unfold powR at b
  unfold diag side powR
  linear_combination x*b - 4*adj t*h.det

theorem first_z :
    diag x z*z + side x y z t*t = 167*z := by
  have b := h.budget
  unfold powR at b
  unfold diag side powR
  linear_combination z*b + adj y*h.det

theorem second_y :
    side x y z t * adj x - diag x z*adj y = 167*adj y := by
  have u := congrArg adj h.det
  simp only [map_sub,map_mul,map_zero] at u
  unfold diag side powR
  linear_combination 4*z*u

theorem second_t :
    adj (side x y z t) * z - diag x z*t = 167*t := by
  simp only [diag,side,powR,map_mul,map_add,map_ofNat,adj_adj]
  linear_combination - adj x*h.det

theorem ann_diag :
    (powR x+powR y)*diag x z = 167*(powR x-powR y) := by
  unfold powR
  linear_combination adj x * first_x h - y * second_y h

theorem ann_side :
    (powR x+powR y)*side x y z t = 167*(2*x*adj y) := by
  unfold powR
  linear_combination adj y * first_x h + x * second_y h

theorem row_energy :
    powR (diag x z) + powR (side x y z t) = 27889 := by
  have b := h.budget
  have u := congrArg adj h.det
  simp only [map_sub,map_mul,map_zero] at u
  unfold powR at b
  simp only [diag,powR,side,map_mul,map_add,map_sub,map_ofNat,adj_adj]
  linear_combination (x*adj x + 4*(z*adj z))*b - 4*(x*t-y*z)*u

end Matrix

theorem matrix_input {W Z U V : R}
    (budget : powR W + powR Z + 2*(powR U+powR V) = 167)
    (relation : adj (W+Z)*U + (W-Z)*adj V = 0) :
    MatrixInput (adj (W+Z)) (W-Z) (-adj V) U := by
  constructor
  · rw [mul_neg,sub_neg_eq_add]
    exact relation
  · simp only [pow_neg,pow_adj]
    unfold powR at *
    simp only [map_add,map_sub]
    linear_combination 2*budget

end
end Legendre.Trip
