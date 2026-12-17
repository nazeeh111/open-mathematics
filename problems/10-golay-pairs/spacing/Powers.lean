import BinarySpacing

/-! The lifting step works in the integral Laurent ring.  Reduction is
by the ideal (2, (1+z^h)^a), written with explicit witnesses. -/
namespace GolaySpacing
open GolayDivision GolayShort GolayDual
set_option maxHeartbeats 5000000
set_option Elab.async false
noncomputable section

def stepMod (h : ℕ) : R := 1+mono (h+1) 1
def zeroAt (h a : ℕ) (p : R) : Prop :=
  ∃ x y : R, p=stepMod h^a*x+2*y

variable {h a b : ℕ} {p q f g u v : R}

lemma zeroAt.plus (hp : zeroAt h a p) (hq : zeroAt h a q) : zeroAt h a (p+q) := by
  obtain ⟨i,j,rfl⟩:=hp
  obtain ⟨k,l,rfl⟩:=hq
  exact ⟨i+k,j+l,by ring⟩

lemma zeroAt.mult (hp : zeroAt h a p) (q : R) : zeroAt h a (p*q) := by
  obtain ⟨i,j,rfl⟩:=hp
  exact ⟨i*q,j*q,by ring⟩

lemma zeroAt.reverse (hp : zeroAt h a p) : zeroAt h a (rev p) := by
  let t:=mono (h+1) 1
  have z : t*rev t=1 := mono_unit (Or.inl rfl) _
  have e : rev (stepMod h)=stepMod h*rev t := by
    change rev (1+t)=(1+t)*rev t
    rw [map_add,map_one,add_mul,one_mul,z,add_comm]
  obtain ⟨i,j,rfl⟩:=hp
  refine ⟨rev t^a*rev i,rev j,?_⟩
  rw [map_add,map_mul,map_pow,e,mul_pow,map_mul,map_ofNat]
  ring

lemma zeroAt.product (hp : zeroAt h a p) (hq : zeroAt h a q)
    (hab : b≤2*a) : zeroAt h b (p*q) := by
  obtain ⟨i,j,rfl⟩:=hp
  obtain ⟨k,l,rfl⟩:=hq
  refine ⟨stepMod h^(2*a-b)*i*k,stepMod h^a*(i*l+j*k)+2*j*l,?_⟩
  have z : stepMod h^b*stepMod h^(2*a-b)=stepMod h^a*stepMod h^a := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le hab,two_mul]
  rw [←mul_assoc _ _ k,←mul_assoc,z]
  ring

def diffGram (p q u v : R) := rev p*u+rev u*p+(rev q*v+rev v*q)

lemma diff_add (p q u v f g : R) :
    diffGram p q (u+f) (v+g)=diffGram p q u v+diffGram p q f g := by
  unfold diffGram
  rw [map_add,map_add]
  ring

theorem diff_kernel (p q : R) (hu : zeroAt h b u) (hv : zeroAt h b v) :
    zeroAt h b (diffGram p q u v) := by
  unfold diffGram
  rw [mul_comm (rev p),mul_comm (rev q)]
  exact ((hu.mult _).plus (hu.reverse.mult _)).plus
    ((hv.mult _).plus (hv.reverse.mult _))

theorem affine_lift (p q : R) (hu : zeroAt h a u) (hv : zeroAt h a v)
    (hab : b≤2*a) :
    zeroAt h b (gram (p+u) (q+v)-gram p q-diffGram p q u v) := by
  have z:= (hu.product hu.reverse hab).plus (hv.product hv.reverse hab)
  rw [show gram (p+u) (q+v)-gram p q-diffGram p q u v=u*rev u+v*rev v by
    unfold gram diffGram
    rw [map_add,map_add]
    ring]
  exact z

lemma from_norm (G : Data 5 17) (h a : ℕ) : zeroAt h a (gram G.a G.b-1) := by
  refine ⟨0,42,?_⟩
  rw [G.g,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem from_lags {x y : Golay.Row} (hx : Golay.binary 170 x) (hy : Golay.binary 170 y)
    (hc : Golay.complementary 170 x y) :
    ∃ (s : ℤ) (G : Data 5 17), (s=1 ∨ s= -1) ∧ Endpoints 170 x y s G ∧
      ∀ h a, zeroAt h a (gram G.a G.b-1) := by
  obtain ⟨s,G,hs,E⟩:=original (d:=5) (e:=17) (by decide) (by decide)
      (by decide) hx hy hc
  exact ⟨s,G,hs,E,from_norm G⟩

#print axioms diff_add
#print axioms diff_kernel
#print axioms affine_lift
#print axioms from_lags
end
end GolaySpacing
