import TripReduction
import TripMatrix

/-! Concentration of a pair of cyclic words of total energy 167². -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1600000

theorem norm_mult (z : I) : normE (167*z) = 27889*normE z := by
  rw [sq_mul]
  norm_num [normE]

theorem separated {x y : I} (c : castE 167 x = castE 167 y) (h : x ≠ y) :
    27889 ≤ normE (x-y) := by
  obtain ⟨v,hv⟩ := (castE_zero 167 _).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr c))
  have vv : v ≠ 0 := by
    rintro rfl
    apply h
    exact sub_eq_zero.mp (by simpa using hv)
  have a : 0 < normE v := lt_of_le_of_ne (sq_nn v) (Ne.symm (mt (sq_eq v).mp vv))
  rw [hv]
  change 27889 ≤ normE (167*v)
  rw [norm_mult]
  omega

theorem dist_upper (x y : I) : 17*normE (x-y) ≤ 18*normE x + 306*normE y := by
  have w : 18*normE x+306*normE y-17*normE (x-y) = normE (x+17*y) := by
    simp [normE]
    ring
  exact sub_nonneg.mp (w.symm ▸ sq_nn _)

theorem norm_congr (x : I) : ((normE x : ℤ):F) = normE (castE 167 x) := by
  simp [normE]

theorem large_gap {d g : R}
    (energy : en d+en g=27889)
    (hd : ∀ i j, castE 167 (d i) = castE 167 (d j))
    (hg : ∀ i j, castE 167 (g i) = castE 167 (g j)) :
    (∃ a : R, d=167*a) ∧ (∃ b : R, g=167*b) := by
  let t : C → ℤ := fun i => normE (d i) + normE (g i)
  have sum : ∑ i, t i = 27889 := by
    simp only [t,sum_add_distrib]
    exact energy
  obtain ⟨i,_,low⟩ := Finset.exists_min_image (univ : Finset C) t univ_nonempty
  have div : (167:ℤ) ∣ 37*t i := by
    change ((167:ℕ):ℤ) ∣ 37*t i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    calc
      _ = ∑ _j : C, (t i : F) := by simp [C,ZMod.card,nsmul_eq_mul]
      _ = ∑ j, (t j : F) := by
        apply sum_congr rfl
        intro j _
        simp only [t,Int.cast_add,norm_congr,hd i j,hg i j]
      _ = ((∑ j, t j : ℤ):F) := by rw [Int.cast_sum]
      _ = 0 := by rw [sum]; decide
  have other : ∃ j, t j ≠ t i := by
    by_contra hn
    have heq (j : C) : t j = t i := by
      by_contra ne
      exact hn ⟨j,ne⟩
    have q : (∑ j, t j) = 37*t i := by
      calc
        _ = ∑ _j : C, t i := sum_congr rfl fun j _ => heq j
        _ = _ := by simp [C,ZMod.card,nsmul_eq_mul]
    omega
  obtain ⟨j,hj⟩ := other
  have m : t j + 36*t i ≤ 27889 := by
    calc
      _ = ∑ k : C, if k=j then t j else t i := by
        have r (k : C) : (if k=j then t j else t i) = (if k=j then t j-t i else 0)+t i := by
          split <;> ring
        simp only [r,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
          card_univ,C,ZMod.card,nsmul_eq_mul]
        ring
      _ ≤ ∑ k, t k := sum_le_sum (fun k hk => by
          split
          · subst k; exact le_rfl
          · exact low k hk)
      _ = _ := sum
  have q : 27889 ≤ normE (d j-d i)+normE (g j-g i) := by
    by_cases a : d j=d i
    · have r : g j ≠ g i := fun h => hj (by simp [t,a,h])
      exact (separated (hg j i) r).trans (le_add_of_nonneg_left (sq_nn _))
    · exact (separated (hd j i) a).trans (le_add_of_nonneg_right (sq_nn _))
  have l : 17*(normE (d j-d i)+normE (g j-g i)) ≤ 18*t j + 306*t i := by
    dsimp only [t]
    linarith [dist_upper (d j) (d i),dist_upper (g j) (g i)]
  have nn : 0 ≤ t i := add_nonneg (sq_nn _) (sq_nn _)
  have divi : (167:ℤ) ∣ t i := by
    obtain ⟨k,hk⟩ := div
    refine ⟨-9*k+2*t i, ?_⟩
    linarith
  have small : t i = 0 := by omega
  have a := sq_nn (d i)
  have b := sq_nn (g i)
  change normE (d i) + normE (g i) = 0 at small
  have di : d i=0 := (sq_eq _).mp (by omega)
  have gi : g i=0 := (sq_eq _).mp (by omega)
  constructor
  · apply (reduce_zero 167 d).mp
    ext u : 1
    rw [reduce_apply, hd u i, di, map_zero, coeff_zero]
  · apply (reduce_zero 167 g).mp
    ext u : 1
    rw [reduce_apply, hg u i, gi, map_zero, coeff_zero]

theorem one_site {x : R} (h : en x=1) : ∃ k : C, ∃ z : I, normE z=1 ∧ x=single k z := by
  have r : ∃ k : C, x k ≠ 0 := by
    by_contra! f
    simp [en,f,normE] at h
  obtain ⟨k,hk⟩ := r
  have a : 1 ≤ normE (x k) := by
    have p := sq_nn (x k)
    have q := mt (sq_eq _).mp hk
    omega
  have u (j : C) (hj : j ≠ k) : x j = 0 := by
    have s : ∑ i ∈ ({j,k} : Finset C), normE (x i) ≤ en x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nn _)
    simp only [hj, mem_singleton, not_false_eq_true, sum_insert, sum_singleton] at s
    exact (sq_eq _).mp (by have := sq_nn (x j); omega)
  have b := (single_le_sum (f:=fun i => normE (x i)) (fun _ _ => sq_nn _) (mem_univ k)).trans_eq h
  refine ⟨k,x k,le_antisymm b a,?_⟩
  ext j : 1
  rw [AddMonoidAlgebra.single_apply]
  split
  · subst j; rfl
  · exact u j (Ne.symm (by assumption))

end
end Legendre.Trip
