import BinaryArray

/-! Reduction at a divisor over the binary field. The integral
calculation divides two times before specializing. In particular it
does not cancel 2 in a quotient ring of characteristic two. -/
namespace ArrayDivision
open Polynomial OddRectangle
noncomputable section
set_option maxHeartbeats 3000000
local notation "F" => ZMod 2

theorem onto : Function.Surjective reduce := by
  exact Polynomial.map_surjective _ (Polynomial.map_surjective _
    (ZMod.ringHom_surjective (Int.castRingHom F)))

theorem even {p : Plane} (zero : reduce p = 0) : (2:Plane) ∣ p := by
  have h : C (2:Polynomial ℤ) ∣ p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    have hc : C (2:ℤ) ∣ p.coeff j := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      have hz := (reduced p j i).symm
      rw [zero, coeff_zero, coeff_zero] at hz
      have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
      simpa using t
    simpa using hc
  simpa using h

private theorem divide {f p : Plane} (hf : reduce f ≠ 0)
    (h : f ∣ 2*p) : f ∣ p := by
  obtain ⟨v,hv⟩ := h
  have z:=congrArg reduce hv
  rw [map_mul,map_mul,map_ofNat,twoB,zero_mul] at z
  obtain ⟨a,rfl⟩:=even ((mul_eq_zero.mp z.symm).resolve_left hf)
  refine ⟨a,mul_left_cancel₀ (show (2:Plane)≠0 from two_ne_zero) ?_⟩
  rw [hv]
  ring

theorem lift {p f : Plane} (h : reduce f ∣ reduce p) :
    ∃ a u : Plane, p = f*a+2*u := by
  obtain ⟨v,hv⟩:=h
  obtain ⟨a,rfl⟩:=onto v
  have z : reduce (p-f*a)=0 := by rw [map_sub,map_mul,hv,sub_self]
  obtain ⟨u,hu⟩:=even z
  exact ⟨a,u,by rw [←hu];ring⟩

variable {K : Type*} [CommRing K]
private theorem specialize {f a b : Plane} (φ : Box →+* K[X])
    (hf : reduce f ≠ 0) (root : φ (reduce f)=0)
    (h : f ∣ 2*(a-b)) : φ (reduce a)=φ (reduce b) := by
  obtain ⟨v,hv⟩:=divide hf h
  apply sub_eq_zero.mp
  rw [←map_sub,←map_sub,hv,map_mul,map_mul,root,zero_mul]

private theorem divsum (φ : Box →+* K[X]) {f a b u v e p z : Plane}
    (hf : reduce f ≠ 0) (root : φ (reduce f)=0)
    (ep : p=f*a+2*u) (ez : z=f*b+2*v) (eq : p+z=2*e) :
    φ (reduce e)= φ (reduce u)+φ (reduce v) := by
  rw [←map_add,←map_add]
  apply specialize φ hf root
  exact ⟨a+b,by rw [mul_sub,←eq,ep,ez];ring⟩

theorem projection (φ : Box →+* K[X]) {f p pr z zr e er k : Plane}
    (hf : reduce f ≠ 0) (root : φ (reduce f)=0)
    (hp : reduce f ∣ reduce p) (hpr : reduce f ∣ reduce pr)
    (hz : reduce f ∣ reduce z) (hzr : reduce f ∣ reduce zr)
    (sum : p+z=2*e) (sumr : pr+zr=2*er)
    (eq : p*pr+z*zr=4*k)
    (a : K[X]) (u : a ∣ φ (reduce e)) (v : a ∣ φ (reduce er)) :
    a ∣ φ (reduce k) := by
  obtain ⟨b,r,ep⟩:=lift hp
  obtain ⟨br,rr,epr⟩:=lift hpr
  obtain ⟨c,s,ez⟩:=lift hz
  obtain ⟨cr,sr,ezr⟩:=lift hzr
  rw [divsum φ hf root ep ez sum] at u
  rw [divsum φ hf root epr ezr sumr] at v
  have d : f ∣ 2*(2*(k-(r*rr+s*sr))) := by
    refine ⟨f*b*br+2*b*rr+2*r*br+f*c*cr+2*c*sr+2*s*cr,?_⟩
    rw [show (2:Plane)*(2*(k-(r*rr+s*sr)))=4*k-4*(r*rr+s*sr) by ring,
      ←eq,ep,epr,ez,ezr]
    ring
  rw [specialize φ hf root (divide hf d),map_add,map_mul,map_mul,map_add,map_mul,map_mul]
  have y : (2:K[X])=0 := by rw [←map_ofNat φ 2,twoB,map_zero]
  have fact (l m a b : K[X]) : l*a+m*b=(l+m)*a+m*(a+b) := by
    rw [show (l+m)*a+m*(a+b)=l*a+m*b+2*(m*a) by ring,y,zero_mul,add_zero]
  rw [fact]
  exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_right v _)

#print axioms projection
end
end ArrayDivision
