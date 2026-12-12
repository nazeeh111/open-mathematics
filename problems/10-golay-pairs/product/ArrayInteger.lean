import RectangleMirror

/-! From the ordinary integer autocorrelation identity to the binary
mirror and product equations, on a box of width d+1 by q+1.
true denotes a negative sign. The first argument indexes the outer
polynomial variable, the second indexes the inner variable. -/
namespace OddRectangle
open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
local notation "F" => ZMod 2
abbrev Plane := Polynomial (Polynomial ℤ)
abbrev ArrayBits := ℕ → ℕ → Bool

def bit (a : Bool) : ℤ := if a then 1 else 0
def turn (d q : ℕ) (x : ArrayBits) : ArrayBits := fun j i => x (q-j) (d-i)
def entries (d q : ℕ) (x : ArrayBits) : Plane :=
  create q (fun j => create d (fun i => bit (x j i)))
def grid (d q : ℕ) : Plane := entries d q (fun _ _ => true)
def signs (d q : ℕ) (x : ArrayBits) : Plane := grid d q-2*entries d q x
def middle (d q : ℕ) : Plane := C (X^d:Polynomial ℤ)*X^q
def norm (d q : ℕ) (x y : ArrayBits) : Prop :=
  signs d q x * signs d q (turn d q x) + signs d q y * signs d q (turn d q y) =
     2*((d+1:ℕ):Plane)*((q+1:ℕ):Plane)*middle d q

def reduce : Plane →+* Box := mapRingHom (mapRingHom (Int.castRingHom F))

theorem raw_coeff (d q j i : ℕ) (x : ArrayBits) :
    ((entries d q x).coeff j).coeff i =
      if j≤q ∧ i≤d then bit (x j i) else 0 := by
  rw [entries,get_create]
  split
  · rw [get_create]
    simp_all
  · rw [coeff_zero,if_neg (by omega)]

theorem reduced (w : Plane) (j i : ℕ) :
    ((reduce w).coeff j).coeff i=((w.coeff j).coeff i:F) := by
  simp [reduce,coeff_map]

theorem grid_eq (d q : ℕ) : reduce (grid d q) = Full d q := by
  ext j i
  rw [grid,reduced,raw_coeff,full_coeff]
  split <;> simp [bit]

theorem full_nz (d q : ℕ) : Full d q ≠ 0 := by
  intro h
  have e:=full_coeff d q 0 0
  simp [h] at e

theorem entries_width (d q : ℕ) (x : ArrayBits) : Width d q (reduce (entries d q x)) := by
  apply by_bits
  intro j i h
  rw [reduced,raw_coeff,if_neg h]
  rfl

theorem middle_eq (d q : ℕ) : reduce (middle d q) = C (X^d:R)*X^q := by
  simp [reduce,middle,Polynomial.map_mul]

theorem raw_sign (d q j i : ℕ) (x : ArrayBits) :
    ((signs d q x).coeff j).coeff i =
    if j≤q ∧ i≤d then (if x j i then -1 else 1) else 0 := by
  rw [signs,grid,two_mul,coeff_sub,coeff_add,coeff_sub,coeff_add,raw_coeff,raw_coeff]
  by_cases h : j≤q ∧ i≤d
  · cases t : x j i <;> simp [bit,h]
  · simp [h]

/-- Twice the area is four times the odd number (2c+1)r. -/
theorem expand_norm (h a ar b br z : Plane)
    (eq : (h-2*a)*(h-2*ar)+(h-2*b)*(h-2*br)=4*z) :
    h*(a+ar+b+br)+2*z=h*h+2*(a*ar+b*br) := by
  apply mul_left_cancel₀ (show (2:Plane)≠0 by exact two_ne_zero)
  calc
    _ = 2*(h*h+2*(a*ar+b*br))+
        (4*z-((h-2*a)*(h-2*ar)+(h-2*b)*(h-2*br))) := by ring
    _ = _ := by rw [eq,sub_self,add_zero]

theorem twice_reduction {h a ar b br z : Plane}
    (e : h*(a+ar+b+br)+2*z=h*h+2*(a*ar+b*br)) (nz : reduce h ≠ 0) :
    reduce (a+ar+b+br)=reduce h := by
  have u:=congrArg reduce e
  rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_ofNat,twoB,
      zero_mul,zero_mul,add_zero,add_zero] at u
  exact mul_left_cancel₀ nz u

theorem divide_again {h a ar b br z t : Plane}
    (e : h*(a+ar+b+br)+2*z=h*h+2*(a*ar+b*br))
    (split : a+ar+b+br=h+2*t) :
    a*ar+b*br=h*t+z := by
  rw [split] at e
  apply mul_left_cancel₀ (show (2:Plane)≠0 by exact two_ne_zero)
  apply add_left_cancel (a:=h*h)
  calc
    _ = h*(h+2*t)+2*z := e.symm
    _ = _ := by ring

def carry (a ar b br : Bool) : Bool :=
  decide (bit a+bit ar+bit b+bit br=3)

theorem digit :
    ∀ a ar b br : Bool, ((bit a+bit ar+bit b+bit br:ℤ):F)=1 →
    (bit a+bit ar+bit b+bit br=1+2*bit (carry a ar b br)) ∧
    (↑(bit ar)+↑(bit (carry a ar b br)):F)=
     (1+↑(bit a)+↑(bit b))*(1+↑(bit a)+↑(bit br)) := by decide +kernel

def carryRow (d q : ℕ) (x y : ArrayBits) : ArrayBits :=
  fun j i => carry (x j i) (turn d q x j i) (y j i) (turn d q y j i)

def sumFour (d q : ℕ) (x y : ArrayBits) : Plane :=
  entries d q x+entries d q (turn d q x)+entries d q y+entries d q (turn d q y)

theorem at_site {d q : ℕ} {x y : ArrayBits}
    (odd : reduce (sumFour d q x y) = reduce (grid d q))
    {j i : ℕ} (h : j≤q ∧ i≤d) :
    ((bit (x j i)+bit (turn d q x j i)+bit (y j i)+bit (turn d q y j i) : ℤ) : F)=1 := by
  have u:=congrArg (fun w : Box => (w.coeff j).coeff i) odd
  dsimp only at u
  rw [reduced,reduced] at u
  simpa only [sumFour,grid,coeff_add,raw_coeff,if_pos h,show bit true=1 by rfl,
    Int.cast_one] using u

theorem exact_carry {d q : ℕ} {x y : ArrayBits}
    (odd : reduce (sumFour d q x y) = reduce (grid d q)) :
    sumFour d q x y=grid d q + 2 * entries d q (carryRow d q x y) := by
  ext j i
  by_cases h : j≤q ∧ i≤d
  · simp only [sumFour,grid,two_mul,coeff_add,raw_coeff,if_pos h,show bit true=1 by rfl]
    simpa only [two_mul] using (digit _ _ _ _ (at_site odd h)).1
  · simp [sumFour,grid,two_mul,coeff_add,raw_coeff,h]

end
end OddRectangle
