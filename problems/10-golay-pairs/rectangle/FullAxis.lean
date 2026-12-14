import Inversion
import CentralShift

/-! The branch where the first agreement mask contains the whole
first-axis sum. The polynomial data refer to the two quotients in
the factor decomposition. Axis sizes in the theorem are d+1,q+1. -/
namespace ArrayDivision
open Polynomial OddRectangle
noncomputable section
set_option maxHeartbeats 4000000
local notation "F" => ZMod 2

theorem masks_four {d q : ℕ} (x y : ArrayBits)
    (hyp : norm d q x y) (k : ℕ) (area : (d+1)*(q+1)=4*(2*k+1)) :
    let s := binaryMask d q x y
    let t := binaryMask d q x (turn d q y)
    let v := joint d q x y
    intersect s t v ∧ s*t=Full d q*v := by
  let z:=((2*k+1:ℕ):Plane)*middle d q
  let a:=entries d q x
  let ar:=entries d q (turn d q x)
  let b:=entries d q y
  let br:=entries d q (turn d q y)
  let h:=grid d q
  have goal : (h-2*a)*(h-2*ar)+(h-2*b)*(h-2*br)=4*(2*z) := by
    unfold norm signs at hyp
    refine hyp.trans ?_
    rw [mul_assoc 2 (((d+1):ℕ):Plane),←Nat.cast_mul,area,Nat.cast_mul,Nat.cast_ofNat]
    unfold z; ring
  have eq:=expand_norm _ _ _ _ _ _ goal
  have odd : reduce (sumFour d q x y) = reduce (grid d q) :=
    twice_reduction eq (by rw [grid_eq]; exact full_nz _ _)
  have v:=congrArg reduce (divide_again eq (exact_carry odd))
  have u:=odd
  change reduce (a+ar+b+br)=reduce (grid d q) at u
  rw [map_add,map_add,map_add,grid_eq] at u
  simp only [map_add,map_mul,map_ofNat,twoB,zero_mul,add_zero] at v
  rw [show reduce h=Full d q from grid_eq _ _] at v
  have w := mask_arithmetic _ _ _ _ _ _ (0:Box) u (by rw [add_zero];exact v)
  rw [add_zero] at w
  exact ⟨joint_ok odd,w⟩

variable {K : Type*} [CommRing K] [IsDomain K]

theorem excludes {d q g : ℕ} (x y : ArrayBits)
    (k : ℕ) (area : (d+1)*(q+1)=4*(2*k+1))
    (G a r : R) (b : Box)
    (factor : interval (q+1)=G*r)
    (first : binaryMask d q x y=C (interval (d+1))*rise (G*a))
    (second : binaryMask d q x (turn d q y)=rise r*b)
    (pal : ∀ j≤g, G.coeff j=G.coeff (g-j))
    (deg : G.natDegree≤g) (weight : G.eval 1=0) (odd : a.eval 1=1)
    (size : Width d g b)
    (sym : ∀ j≤g, b.coeff (g-j)+reflect d (b.coeff j)=interval (d+1)*C (G.coeff j))
    (ev : R →+* K) (root : ev (interval (d+1))=0)
    (h : ℕ) (inv : ev X*(ev X)^(2^h)=1) : ¬norm d q x y := by
  intro pair
  obtain ⟨meet,eq⟩ := masks_four x y pair k area
  have fact : joint d q x y=b*rise a := by
    apply mul_left_cancel₀ (full_nz d q)
    rw [←eq,first,second,Full,factor,rise,rise,rise,rise,Polynomial.map_mul,Polynomial.map_mul]
    ring
  have nz : ev X ≠ 0 := left_ne_zero_of_mul (inv.symm ▸ one_ne_zero)
  have same : ∀ j≤g, ev (b.coeff (g-j))=ev (reflect d (b.coeff j)) := by
    intro j hj
    have z:=congrArg ev (sym j hj)
    rw [map_add,map_mul,root,zero_mul] at z
    exact (neg_eq_of_add_eq_zero_left z).symm.trans
      (neg_eq_of_add_eq_zero_left (by rw [←map_add,cancel twoR,map_zero]))
  have hv : b.map ev ∣ (joint d q x y).map ev := by
    rw [fact,Polynomial.map_mul]; exact dvd_mul_right _ _
  obtain ⟨i,_,mono,ne⟩ := common_monomial x y pair k area (C (interval (d+1)))
    (C_ne_zero.mpr (interval_ne d)) (dvd_mul_right _ _)
    (by rw [first];exact dvd_mul_right _ _) ev (by rw [map_C,root,map_zero]) nz
    (b.map ev)
    (by rw [Polynomial.map_add,first,Polynomial.map_mul,map_C,root,map_zero,zero_mul,zero_add]
        exact hv)
    (by rw [Polynomial.map_add,second,Polynomial.map_mul]; exact dvd_add (dvd_mul_left _ _) hv)
  have hi : i≤g := by
    by_contra hh
    have no : b.natDegree < i := size.1.trans_lt (by omega)
    have z := congrArg (fun p : K[X] => p.coeff i) mono
    simp only [coeff_map,coeff_C_mul_X_pow,if_pos rfl,
      coeff_eq_zero_of_natDegree_lt no,map_zero] at z
    exact ne z.symm
  have mid := centered ev inv b size same i hi _ ne mono
  subst g
  apply (one_ne_zero : (1:F)≠0)
  rw [←odd]
  apply central_shift G a i deg pal weight
  intro j hj
  by_contra bad
  have zero : (G*a).coeff (i+j)=0 := by
    have bin : ∀ t:F, t=0 ∨ t=1 := by decide +kernel
    exact (bin _).resolve_right bad
  have z : (joint d q x y).coeff (i+j)=0 := by
    ext l
    rw [meet,first,coeff_C_mul,rise,coeff_map,zero,map_zero,mul_zero,coeff_zero,zero_mul]
  have u : ((joint d q x y).map ev).coeff (i+j)=0 := by rw [coeff_map,z,map_zero]
  rw [fact,Polynomial.map_mul,mono,mul_assoc,mul_comm (X^i),coeff_C_mul,
    add_comm i j,coeff_mul_X_pow,coeff_map,rise,coeff_map,hj,map_one,map_one,mul_one] at u
  exact ne u

#print axioms excludes
end
end ArrayDivision
