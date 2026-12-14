import DoubleDivision

/-! The specialization obstruction for a rectangular pair of area
four times an odd integer. The parameters d,q are the last indices.
The pair is given by its two sign bit arrays. -/
namespace ArrayDivision
open Polynomial OddRectangle
noncomputable section
set_option maxHeartbeats 4000000
variable {K : Type*} [CommRing K] [IsDomain K]

private theorem negB (x : Box) : -x=x := neg_eq_of_add_eq_zero_left (cancel twoB x)

private theorem norm_step (h a ar b br k : Plane)
    (eq : (h-2*a)*(h-2*ar)+(h-2*b)*(h-2*br)=4*(2*k)) :
    (h-a-b)*(h-ar-br)+(br-ar)*(b-a)=4*k := by
  apply mul_left_cancel₀ (show (2:Plane)≠0 from two_ne_zero)
  rw [show (2:Plane)*(4*k)=4*(2*k) by ring,←eq]
  ring

private theorem support (h a ar b br t : Box) (e : a+ar+b+br=h) :
    h-ar-br=h+a+b+h ∧ br-ar=h+a+b ∧ b-a=h+a+b+h ∧
    br-t=h+a+b+(ar+t) ∧ b-t=h+a+br+(ar+t) := by
  simp only [sub_eq_add_neg,negB]
  have u : h+a+b=ar+br := by
    rw [←e,show a+ar+b+br+a+b=(a+b)+(a+b)+(ar+br) by ac_rfl,cancel twoB,zero_add]
  have v : h+a+br=ar+b := by
    rw [←e,show a+ar+b+br+a+br=(a+br)+(a+br)+(ar+b) by ac_rfl,cancel twoB,zero_add]
  have w : h+ar+br=a+b := by
    rw [←e,show a+ar+b+br+ar+br=(ar+br)+(ar+br)+(a+b) by ac_rfl,cancel twoB,zero_add]
  rw [u,v,w,show ar+br+h=a+b by rw [add_comm _ h,←add_assoc,w]]
  rw [show ar+br+(ar+t)=ar+ar+(br+t) by ac_rfl,
    show ar+b+(ar+t)=ar+ar+(b+t) by ac_rfl,cancel twoB,zero_add,zero_add]
  simp only [add_comm b a,add_comm br ar,true_and,and_self]

theorem common_monomial {d q : ℕ} (x y : ArrayBits)
    (hyp : norm d q x y) (k : ℕ) (area : (d+1)*(q+1)=4*(2*k+1))
    (f : Box) (nz : f≠0) (full : f ∣ Full d q) (agree : f ∣ binaryMask d q x y)
    (ev : R →+* K) (root : f.map ev=0) (nonzero : ev X ≠ 0)
    (v : K[X]) (left : v ∣ (binaryMask d q x y+joint d q x y).map ev)
    (right : v ∣ (binaryMask d q x (turn d q y)+joint d q x y).map ev) :
    ∃ j : ℕ, j≤q ∧ v=C (v.eval 1)*X^j ∧ v.eval 1≠0 := by
  let z:=((2*k+1:ℕ):Plane)*middle d q
  let a:=entries d q x
  let ar:=entries d q (turn d q x)
  let b:=entries d q y
  let br:=entries d q (turn d q y)
  let t:=entries d q (carryRow d q x y)
  let h:=grid d q
  have goal : (h-2*a)*(h-2*ar)+(h-2*b)*(h-2*br)=4*(2*z) := by
    unfold norm signs at hyp
    refine hyp.trans ?_
    rw [mul_assoc 2 (((d+1):ℕ):Plane),←Nat.cast_mul,area,Nat.cast_mul,Nat.cast_ofNat]
    unfold z; ring
  have hu : reduce (sumFour d q x y) = reduce (grid d q) :=
    twice_reduction (expand_norm _ _ _ _ _ _ goal) (by rw [grid_eq]; exact full_nz _ _)
  have hc : a+ar+b+br=h+2*t:=exact_carry hu
  change reduce (a+ar+b+br)=reduce h at hu
  rw [map_add,map_add,map_add] at hu
  have hh : reduce h=Full d q:=grid_eq _ _
  obtain ⟨s₁,s₂,s₃,u₁,u₂⟩:=support _ _ _ _ _ (reduce t) hu
  have hp : f ∣ reduce (h-a-b) := by
    rw [map_sub,map_sub,sub_eq_add_neg,sub_eq_add_neg,negB,negB,hh]; exact agree
  have hp' : f ∣ reduce (h-ar-br) := by rw [map_sub,map_sub,s₁,hh];exact dvd_add agree full
  have hz : f ∣ reduce (br-ar) := by rw [map_sub,s₂,hh];exact agree
  have hz' : f ∣ reduce (b-a) := by rw [map_sub,s₃,hh];exact dvd_add agree full
  have sum : (h-a-b)+(br-ar)=2*(br-t) := by
    rw [show h=a+ar+b+br-2*t by rw [hc];ring];ring
  have sum' : (h-ar-br)+(b-a)=2*(b-t) := by
    rw [show h=a+ar+b+br-2*t by rw [hc];ring];ring
  have l : v ∣ mapRingHom ev (reduce (br-t)) := by rw [map_sub,u₁,hh];exact left
  have r : v ∣ mapRingHom ev (reduce (b-t)) := by rw [map_sub,u₂,hh];exact right
  obtain ⟨f,rfl⟩:=onto f
  have dv:=projection (mapRingHom ev) nz root hp hp' hz hz' sum sum'
    (norm_step _ _ _ _ _ _ goal) v l r
  have rz : reduce z=C (X^d:R)*X^q := by
    rw [show z=((2*k+1:ℕ):Plane)*middle d q by rfl,map_mul,middle_eq,map_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,twoB,zero_mul,Nat.cast_one,zero_add,one_mul]
  rw [rz] at dv
  change v ∣ (C (X^d:R)*X^q).map ev at dv
  rw [Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_pow] at dv
  obtain ⟨w,hw⟩:=dv
  obtain ⟨i,j,ij,vi,_⟩:=one_term _ (pow_ne_zero d nonzero) q v w hw.symm
  refine ⟨i,by omega,vi,?_⟩
  intro zero
  rw [zero,map_zero,zero_mul] at vi
  rw [vi,zero_mul] at hw
  exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero d nonzero)) (pow_ne_zero q X_ne_zero) hw

#print axioms common_monomial
end
end ArrayDivision
