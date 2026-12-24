import TripReduction
import TripMatrix

/-! The real coordinates of the short words give a nonconstant annihilator. -/
namespace Legendre.Trip
open Finset Eis
noncomputable section
set_option maxHeartbeats 1200000

theorem re_bound (v : I) (h : normE v ≤ 1) : -1 ≤ v.re ∧ v.re ≤ 1 := by
  have p : 4*normE v = (2*v.im - v.re)^2 + 3*v.re^2 := by unfold normE; ring
  have l : 3*v.re^2 ≤ 4 := by linarith [sq_nonneg (2*v.im - v.re)]
  constructor
  · by_contra t
    have r : v.re ≤ -2 := by omega
    nlinarith
  · by_contra t
    have r : 2 ≤ v.re := by omega
    nlinarith

theorem coeff_bound {v : R} (hv : Allowed v) (i : C) :
    -37 ≤ ((powR v) i).re ∧ ((powR v) i).re ≤ 37 := by
  rw [powR,times,re_sum]
  have f (j : C) : -1 ≤ (v j * adj v (i-j)).re ∧ (v j * adj v (i-j)).re ≤ 1 := by
    apply re_bound
    rw [sq_mul,adj_apply,sq_conj]
    have p := mul_le_mul (sq_le (hv j)) (sq_le (hv (-(i-j)))) (sq_nn _) zero_le_one
    simpa using p
  constructor
  · calc
      _ = ∑ _ : C, (-1:ℤ) := by simp [C,ZMod.card]
      _ ≤ _ := sum_le_sum fun j _ => (f j).1
  · calc
      _ ≤ ∑ _ : C, (1:ℤ) := sum_le_sum fun j _ => (f j).2
      _ = _ := by simp [C,ZMod.card]

theorem short_nonflat {W Z U V : R} (hw : Allowed W) (hz : Allowed Z)
    (hu : Allowed U) (hv : Allowed V)
    (b : powR W+powR Z+2*(powR U+powR V)=167) :
    ∃ t : C, castE 167 ((powR W+powR Z) 0) ≠ castE 167 ((powR W+powR Z) t) := by
  let e := powR W+powR Z
  have weights := sign_en b
  have axis := sign_total b
  have d : 19 ≤ (e 0).re := by
    dsimp only [e]
    rw [coeff_add,add_re,pow_coeff,pow_coeff]
    have a := en_le hu
    have c := en_le hv
    omega
  by_contra h
  have c (i : C) : castE 167 (e 0) = castE 167 (e i) :=
    by by_contra hh; exact h ⟨i,hh⟩
  have flat (j : C) : (e j).re = (e 0).re := by
    have a := congrArg Eis.re (c j)
    simp only [castE_re] at a
    have q : (167:ℤ) ∣ (e 0).re-(e j).re := by
      change ((167:ℕ):ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,a,sub_self]
    have f (i : C) : -74 ≤ (e i).re ∧ (e i).re ≤ 74 := by
      dsimp only [e]
      rw [coeff_add,add_re]
      have p := coeff_bound hw i
      have r := coeff_bound hz i
      omega
    have m := f 0
    have n := f j
    omega
  have sm : (total e).re = 37*(e 0).re := by
    change (∑ i, e i).re = _
    rw [re_sum]
    simp [flat,C,ZMod.card]
  have a : (total e).re = normE (total W)+normE (total Z) := by
    simp only [e,powR,map_add,map_mul,total_adj,add_re,sq_re]
  linarith [sq_nn (total U),sq_nn (total V)]

end
end Legendre.Trip
