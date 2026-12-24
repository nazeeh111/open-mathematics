import TripMinimum
import TripBounds
import TripDescent

/-! At full correlation equality the matrix has one off-diagonal monomial. -/
namespace Legendre.Trip
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1300000

theorem en167 (u : R) : en (167*u) = 27889 * en u := by
  simp only [en,coeff_nmul,norm_mult,mul_sum]

theorem real_unit {z : I} (h : normE z=1) (hz : conjugate z=z) :
    z=1 ∨ z= -1 := by
  have u := congrArg Eis.im hz
  simp only [conj_im] at u
  have t : z.im=0 := by omega
  have v : (z.re)^2=1 := by simpa [normE,t] using h
  have r : z.re=1 ∨ z.re= -1 := by
    have q : (z.re-1)*(z.re+1)=0 := by nlinarith
    rcases mul_eq_zero.mp q with b | b <;> omega
  rcases r with b|b
  · left; ext <;> simp [t,b]
  · right; ext <;> simp [t,b]

theorem adj_single (k : C) (a : I) : adj (single k a : R) = single (-k) (conjugate a) := by
  ext j : 1
  rw [adj_apply,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply]
  by_cases h : k = -j
  · simp [h]
  · simp [neg_eq_iff_eq_neg,h]

theorem unit_central {d : R} (h : en d=1) (hd : adj d=d) : d=1 ∨ d= -1 := by
  obtain ⟨k,z,hz,rfl⟩ := one_site h
  have a := congrArg (fun v : R => v k) hd
  dsimp only at a
  rw [adj_single,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply,if_pos rfl] at a
  have v : -k=k := by
    by_contra bad
    rw [if_neg bad] at a
    rw [← a] at hz
    simp [normE] at hz
  rw [if_pos v] at a
  have l : ∀ i : C, -i=i → i=0 := by decide
  rw [l _ v]
  rcases real_unit hz a with e|e
  · left; rw [e,AddMonoidAlgebra.one_def]
  · right
    ext i : 1
    rw [e,coeff_neg,AddMonoidAlgebra.single_apply,coeff_one]
    by_cases b : i=0
    · simp [b]
    · rw [if_neg (Ne.symm b),if_neg b,neg_zero]

theorem reduce167_ann {e d a : R} (h : 2*e*d = 167*a) :
    reduce 167 (e*d) = 0 := by
  have q : reduce 167 (2*(e*d)) = 0 :=
    (reduce_zero 167 _).mpr ⟨a,by rw [← mul_assoc,h]; rfl⟩
  ext i : 1
  rw [coeff_zero]
  apply cancel167 (z:=(2:B)) (by decide)
  have r := congrArg (fun x : S => x i) q
  rw [map_mul,map_ofNat] at r
  dsimp only at r
  rw [coeff_nmul,coeff_zero] at r
  simpa only [coeff_zero,mul_zero,sub_zero] using r

theorem factor_line {x y z t : R} (h : MatrixInput x y z t) (nz : z ≠ 0) (nt : t ≠ 0)
    (hd : ∀ i j, castE 167 (diag x z i) = castE 167 (diag x z j))
    (hg : ∀ i j, castE 167 (side x y z t i) = castE 167 (side x y z t j)) :
    ∃ g : R, en g = 1 ∧ x=g*y ∧ z=g*t := by
  let D := diag x z
  let G := side x y z t
  have energy : en D+en G=27889 := by
    have p := congrArg (fun u : R => (u 0).re) (row_energy h)
    simpa [coeff_add,pow_coeff] using p
  obtain ⟨⟨d,hd'⟩,⟨g,hg'⟩⟩ := large_gap energy hd hg
  rw [hd',hg',en167,en167] at energy
  have a : en d+en g=1 := by omega
  change diag x z = _ at hd'
  change side x y z t = _ at hg'
  have h1 := first_z h
  have h2 := second_t h
  rw [hd',hg'] at h1 h2
  have zero : en d = 0 := by
    by_contra ne
    have aa := en_nn d
    have bb := en_nn g
    have gz := en_zero (x:=g) (by omega)
    have sym : adj d=d := by
      apply nat_cancel 167 (by decide)
      have v := diag_conj x z
      rw [hd',map_mul,map_ofNat] at v
      exact v
    rw [gz,mul_zero] at h1 h2
    rcases unit_central (show en d=1 by omega) sym with v|v
    · rw [v,mul_one,map_zero,zero_mul] at h2
      apply nt
      apply nat_cancel 334 (by decide)
      change (334:R)*t=334*0
      linear_combination -h2
    · rw [v,mul_neg,mul_one,zero_mul] at h1
      apply nz
      apply nat_cancel 334 (by decide)
      change (334:R)*z=334*0
      linear_combination -h1
  have hz := en_zero zero
  refine ⟨g,by omega,?_,?_⟩
  · have v := first_x h
    rw [hd',hg',hz,mul_zero,zero_mul,zero_add,mul_assoc] at v
    exact nat_cancel 167 (by decide) v.symm
  · rw [hz,mul_zero,zero_mul,zero_add,mul_assoc] at h1
    exact nat_cancel 167 (by decide) h1.symm

theorem offdiag {W Z U V : R} (hw : Allowed W) (hz : Allowed Z)
    (hu : Allowed U) (hv : Allowed V)
    (b : powR W+powR Z+2*(powR U+powR V)=167)
    (r : adj (W+Z)*U + (W-Z)*adj V = 0) :
    ∃ g : R, en g=1 ∧ adj (W+Z)=g*(W-Z) ∧ -adj V=g*U := by
  have h := matrix_input b r
  have n := sign_en b
  have w := en_le hw
  have z := en_le hz
  have u := en_le hu
  have v := en_le hv
  have nz : -adj V ≠ 0 := by
    intro q
    have vv : V = 0 := by simpa using congrArg adj q
    have : en V=0 := by simp [vv,en,normE]
    omega
  have nt : U ≠ 0 := by
    intro q
    have : en U=0 := by simp [q,en,normE]
    omega
  have self : adj (powR W+powR Z) = powR W+powR Z := by simp
  obtain ⟨i,ne⟩ := short_nonflat hw hz hu hv b
  have ann := ann_diag h
  have side_ann := ann_side h
  rw [pow_double] at ann side_ann
  exact factor_line h nz nt (coeff_flat self (reduce167_ann ann) ne)
    (coeff_flat self (reduce167_ann side_ann) ne)

end
end Legendre.Trip
