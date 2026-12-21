import Std

/-! Projection arithmetic and a sum of five lists in the quinary plane. -/
namespace AJT.Critical

theorem rankTen (h k c t w : Nat)
    (hs : h ≤ 2) (rk : 5 ≤ k+h) (directions : c ≤ 3)
    (size : w+h ≤ 13+k) (pencil : 11 ≤ (c+2)*t)
    (tail : 11+(k-2)*t ≤ w) :
    h = 2 ∧ k = 3 ∧ w = 14 := by
  have := Nat.mul_le_mul_right t (show c+2 ≤ 5 by omega)
  have := Nat.mul_le_mul_left (k-2) (show 3 ≤ t by omega)
  omega

theorem rankFifteen (q h k c t w : Nat)
    (hs : h ≤ q) (order : 2 ≤ q)
    (rk : 14 ≤ k+2*q+h) (directions : c+5*q+h+k ≤ 27)
    (size : w+h ≤ 17+k) (pencil : 12 ≤ (c+2)*t)
    (tail : 12+(k-2)*t ≤ w)
    (basis : c = 0 → 8*k ≤ w)
    (circuit : c = 1 → 4*(k+1) ≤ w) :
    (q = 3 ∧ t = 2 ∧ c = 4 ∧ k+h = 8 ∧ 2*k+8 ≤ w ∧ w ≤ 2*k+9) ∨
    (q = 4 ∧ c = 1 ∧ k+h = 6 ∧ 2 ≤ k ∧ k ≤ 3 ∧ w ≤ 2*k+11) := by
  have := Nat.mul_le_mul_right t (show c+2 ≤ 9 by omega)
  have := Nat.mul_le_mul_left (k-2) (show 2 ≤ t by omega)
  by_cases ht : 3 ≤ t
  · have := Nat.mul_le_mul_left (k-2) ht
    omega
  · have := Nat.mul_le_mul_left (c+2) (show t ≤ 2 by omega)
    omega

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem profiles (a b c : Nat) (ord : 1 ≤ a ∧ a ≤ b ∧ b ≤ c)
    (weight : a+b+c ≤ 15) (distance : 8 ≤ a+b)
    (split : a+b = 8 → 7 ≤ c) :
    (a,b,c) ∈ [(4,5,5),(1,7,7),(2,6,7),(3,5,7),
      (3,6,6),(4,4,7),(4,5,6),(5,5,5)] := by
  have : c=5 ∨ c=6 ∨ c=7 := by omega
  rcases this with rfl | rfl | rfl <;> simp <;> omega

theorem lastRank (h k c w : Nat) (shifts : h ≤ 5)
    (rank : 9 ≤ k+h) (directions : k+c+h ≤ 11)
    (labels : w+h ≤ 21+k)
    (basis : c = 0 → 8*k ≤ w)
    (circuit : c = 1 → 4*(k+1) ≤ w)
    (plane : c = 2 → 5 ≤ k → 12+3+8+4*(k-5) ≤ w) :
    h = 5 ∧ k = 4 ∧ w ≤ 20 ∧
    ((c = 1 ∧ w = 20) ∨ c = 2) := by omega

theorem sixWeights (a b c d e f : Nat)
    (ord : 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ f)
    (weight : a+b+c+d+e+f ≤ 20) (pencil : 12 ≤ a+b+c+d) :
    (a,b,c,d,e,f) ∈ [(3,3,3,3,3,3),(3,3,3,3,3,4),
      (1,3,4,4,4,4),(2,2,4,4,4,4),(2,3,3,4,4,4),
      (3,3,3,3,3,5),(3,3,3,3,4,4)] := by
  have : (a=3 ∧ b=3 ∧ c=3 ∧ d=3) ∨
      (d=4 ∧ e=4 ∧ f=4 ∧ (a=1 ∨ a=2)) := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ <;>
    simp <;> omega

/-- Four horizontal choices plus a subset of steps on slopes 1, 2, 3, 4.
Encode a point as x+5y using representatives in [0,5). -/
def sumPoint (a b c d mask : Nat) : Nat :=
  let x := mask % 4
  let u := a * (mask / 4 % 2)
  let v := b * (mask / 8 % 2)
  let w := c * (mask / 16 % 2)
  let z := d * (mask / 32 % 2)
  (x+u+v+w+z)%5 + 5*((u+2*v+3*w+4*z)%5)

def size (a b c d : Nat) : Nat :=
  ((List.range 64).map (sumPoint a b c d)).eraseDups.length

theorem sumset :
    ∀ i j k l : Fin 2,
    size (1+i.val) (1+j.val) (1+k.val) (1+l.val) =
      if (i,j,k,l) = (0,1,1,0) ∨ (i,j,k,l) = (1,0,0,1) then 23 else 25 := by
  decide +kernel

#print axioms rankTen
#print axioms rankFifteen
#print axioms profiles
#print axioms lastRank
#print axioms sixWeights
#print axioms sumset

end AJT.Critical
