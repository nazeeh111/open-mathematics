import ArrayInteger

/-! The two-variable ordinary correlation problem, from binary signs.
The identity in 'norm' has integer coefficients. The comparison
in the final theorem is at every coefficient of the ordinary product. -/
namespace OddRectangle
open Polynomial
noncomputable section
set_option maxHeartbeats 2600000
local notation "F" => ZMod 2

def binaryMask (d q : ℕ) (x y : ArrayBits) : Box :=
  Full d q + reduce (entries d q x) + reduce (entries d q y)

private theorem bit_mask {d q i j : ℕ} (x y : ArrayBits) (h : j≤q ∧ i≤d) :
    ((binaryMask d q x y).coeff j).coeff i=1+↑(bit (x j i))+↑(bit (y j i)) := by
  simp only [binaryMask,coeff_add,full_coeff,reduced,raw_coeff,if_pos h]

private theorem mask_width (d q : ℕ) (x y : ArrayBits) : Width d q (binaryMask d q x y) :=
  add_width (add_width (full_width d q) (entries_width _ _ _)) (entries_width _ _ _)

private theorem mirrors {d q : ℕ} {x y : ArrayBits}
    (odd : reduce (sumFour d q x y) = reduce (grid d q)) :
    BoxMirror d q (binaryMask d q x y) ∧ BoxMirror d q (binaryMask d q x (turn d q y)) := by
  have step (j i : ℕ) (hj : j≤q) (hi : i≤d) :
      let a := (bit (x (q-j) i):F)
      let b := (bit (x j (d-i)):F)
      let c := (bit (y (q-j) i):F)
      let e := (bit (y j (d-i)):F)
      a+b+c+e=1 := by
    have u:=at_site odd (show q-j≤q ∧ i≤d by omega)
    simpa only [turn,show q-(q-j)=j by omega,Int.cast_add] using u
  constructor
  · intro j i hj hi
    rw [bit_mask _ _ (by omega),bit_mask _ _ (by omega)]
    have eq:=step j i hj hi
    dsimp only at eq
    calc
      _ = (1+1:F) + (↑(bit (x (q-j) i))+↑(bit (x j (d-i)))+
          ↑(bit (y (q-j) i))+↑(bit (y j (d-i)))) := by ac_rfl
      _ = _ := by rw [eq,cancel two,zero_add]
  · intro j i hj hi
    rw [bit_mask _ _ (by omega),bit_mask _ _ (by omega)]
    simp only [turn,show q-(q-j)=j by omega,show d-(d-i)=i by omega]
    have eq:=step j i hj hi
    dsimp only at eq
    calc
      _ = (1+1:F) + (↑(bit (x (q-j) i))+↑(bit (x j (d-i)))+
          ↑(bit (y (q-j) i))+↑(bit (y j (d-i)))) := by ac_rfl
      _ = _ := by rw [eq,cancel two,zero_add]

def joint (d q : ℕ) (x y : ArrayBits) : Box :=
  reduce (entries d q (turn d q x))+reduce (entries d q (carryRow d q x y))

theorem joint_ok {d q : ℕ} {x y : ArrayBits}
    (odd : reduce (sumFour d q x y) = reduce (grid d q)) :
    intersect (binaryMask d q x y) (binaryMask d q x (turn d q y)) (joint d q x y) := by
  intro l i
  by_cases h : l≤q ∧ i≤d
  · rw [bit_mask _ _ h,bit_mask _ _ h]
    simp only [joint,coeff_add,reduced,raw_coeff,if_pos h]
    exact (digit _ _ _ _ (at_site odd h)).2
  · rw [outside (mask_width _ _ _ _) h,zero_mul]
    simp [joint,coeff_add,reduced,raw_coeff,h]

theorem mask_arithmetic (h a ar b br w m : Box)
    (e : a+ar+b+br=h) (norm : a*ar+b*br=h*w+m) :
    (h+a+b)*(h+a+br)=h*(ar+w)+m := by
  calc
    _ = a*ar+b*br+h*ar+(h+a)*(h+a+b+br-ar) := by ring
    _ = _ := by
      have zero : h+a+b+br-ar=0 := by
        rw [←e,show (a+ar+b+br)+a+b+br-ar=(a+b+br)+(a+b+br) by ring,cancel twoB]
      rw [zero,mul_zero,add_zero,norm];ring

theorem all_masks {d q : ℕ} (x y : ArrayBits)
    (hyp : norm d q x y) (k : ℕ)
    (area : (d+1)*(q+1)=2*(2*k+1)) :
    let s := binaryMask d q x y
    let t := binaryMask d q x (turn d q y)
    let v := joint d q x y
    Width d q s ∧ Width d q t ∧ BoxMirror d q s ∧ BoxMirror d q t ∧
    intersect s t v ∧ s*t=Full d q*v + C (X^d:R)*X^q := by
  let z:=((2*k+1:ℕ):Plane)*middle d q
  let a:=entries d q x
  let ar:=entries d q (turn d q x)
  let b:=entries d q y
  let br:=entries d q (turn d q y)
  have goal : (grid d q-2*a)*(grid d q-2*ar)+(grid d q-2*b)*(grid d q-2*br)=4*z := by
    unfold norm signs at hyp
    refine hyp.trans ?_
    rw [mul_assoc 2 (((d+1):ℕ):Plane),←Nat.cast_mul,area,Nat.cast_mul,Nat.cast_ofNat]
    unfold z; ring
  have h:=expand_norm _ _ _ _ _ _ goal
  have odd : reduce (sumFour d q x y) = reduce (grid d q) :=
    twice_reduction h (by rw [grid_eq]; exact full_nz _ _)
  have pair:=divide_again h (exact_carry odd)
  have v:=congrArg reduce pair
  have u:=odd
  change reduce (a+ar+b+br)=reduce (grid d q) at u
  rw [map_add,map_add,map_add,grid_eq] at u
  have rz : reduce z=C (X^d:R)*X^q := by
    rw [show z=((2*k+1:ℕ):Plane)*middle d q by rfl,map_mul,middle_eq,map_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,twoB,zero_mul,Nat.cast_one,zero_add,one_mul]
  simp only [map_add,map_mul,grid_eq,rz] at v
  exact ⟨mask_width _ _ _ _,mask_width _ _ _ _,(mirrors odd).1,(mirrors odd).2,
    joint_ok odd,mask_arithmetic _ _ _ _ _ _ _ u v⟩

/-- A binary rectangular Golay pair cannot have a nontrivial odd width
and a height twice an odd positive integer. Width and height in 'norm'
are given by their largest indices. True denotes -1, false denotes 1. -/
theorem no_rectangle (c k : ℕ) (hc : 0<c) (x y : ArrayBits) :
    ¬ norm (2*c) (2*(2*k+1)-1) x y := by
  intro pair
  have area : (2*c+1)*(2*(2*k+1)-1+1)=2*(2*(2*c*k+c+k)+1) := by
    rw [show 2*(2*k+1)-1+1=2*(2*k+1) by omega]
    ring
  obtain ⟨hs,ht,ms,mt,v,eq⟩ := all_masks x y pair _ area
  exact no_masks c (2*k+1) hc (by omega) _ _ _ hs ht ms mt v eq

#print axioms raw_sign
#print axioms no_rectangle
end
end OddRectangle
