import Std

/-! Numerical inequalities for the three ranks, the fourth-power
obstruction and the four-list correction plane, over natural numbers. -/
namespace AJT.Polar

theorem rankEleven (h k c t w : Nat)
    (rank : 6 ≤ k+h) (checks : c ≤ 4)
    (budget : w+h ≤ 14+k) (bound : 15 ≤ (c+3)*t)
    (support : 15+(k-3)*t ≤ w) : False := by
  have := Nat.mul_le_mul_right t (show c+3 ≤ 7 by omega)
  have := Nat.mul_le_mul_left (k-3) (show 3 ≤ t by omega)
  omega

theorem rootLength (q m : Nat) (large : 3 ≤ q)
    (top : m ≤ 25) (rank : 10+5+5*q ≤ q+m+q) :
    q = 3 ∧ (m = 24 ∨ m = 25) := by omega

def sliceRank (t : Nat) := t*(t+1)/2 - if t%5 = 3 then 1 else 0

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem pencilBound : ∀ r t : Fin 10,
    7 ≤ r.val → t.val ≤ r.val → 2*r.val ≤ t.val+10 →
    (if r.val = 7 then 16 else if r.val = 8 then 25 else 37) ≤
      sliceRank t.val + 2*(r.val-t.val) := by
  decide +kernel

theorem rankSixteen (q h k c t w : Nat)
    (large : 2 ≤ q) (shifts : h ≤ q)
    (rank : 15 ≤ k+2*q+h) (checks : c+5*q+h+k ≤ 29)
    (budget : w+h ≤ 18+k) (bound : 12 ≤ (c+2)*t)
    (support : 12+(k-2)*t ≤ w)
    (basis : c = 0 → 8*k ≤ w)
    (single : c = 1 → 4*(k+1) ≤ w)
    (seven : c = 2 → 5 ≤ k → 12+3+8+4*(k-5) ≤ w) :
    (q = 3 ∧ t = 2 ∧ 4 ≤ c ∧ c ≤ 5 ∧ 2*k+8 ≤ w ∧ w ≤ 2*k+9) ∨
    (q = 4 ∧ ((c = 2 ∧ h = 3 ∧ k = 4 ∧ w ≤ 19) ∨
      (1 ≤ c ∧ c ≤ 2 ∧ h = 4 ∧ k = 3 ∧ w ≤ 17))) := by
  have := Nat.mul_le_mul_right t (show c+2 ≤ 10 by omega)
  have := Nat.mul_le_mul_left (k-2) (show 2 ≤ t by omega)
  by_cases four : q = 4
  · right
    constructor
    · exact four
    omega
  left
  have ht : t ≤ 2 := by
    apply Classical.byContradiction; intro h
    have := Nat.mul_le_mul_left (k-2) (show 3 ≤ t by omega)
    omega
  have := Nat.mul_le_mul_left (c+2) ht
  omega

theorem disjointPairs (low marks r : Nat)
    (disjoint : r + low ≤ 12) (count : 18 ≤ 2*marks+2*low)
    (slack : 12+marks+3 ≤ 2*r) :
    low = 0 ∧ marks = 9 ∧ r = 12 := by omega

theorem sharedMark (a b l r : Nat)
    (ab : 5 ≤ a ∧ a ≤ 6 ∧ 5 ≤ b ∧ b ≤ 6)
    (share : 1 ≤ l ∧ l ≤ 3)
    (common : r+4 ≤ a+b)
    (two : 2 ≤ l → r+5 ≤ a+b)
    (slack : 9+(2*a-9)+(2*b-9)-l+3 ≤ 2*r) :
    False := by omega

/-- The four lists are translated to progressions in directions
(1,0), (0,1), (1,1), (1,t). Points are encoded as x+5y. -/
def fourPoint (t a b c m : Nat) : Nat :=
  let x := m % 4
  let u := a * (m / 4 % 3)
  let v := b * (m / 12 % 2)
  let w := c * (m / 24 % 2)
  (x+v+w)%5 + 5*((u+v+t*w)%5)

def listSize (t a b c : Nat) : Nat :=
  ((List.range 48).map (fourPoint t a b c)).eraseDups.length

theorem fourLists : ∀ t : Fin 3, ∀ a b c : Fin 2,
    23 ≤ listSize (2+t.val) (1+a.val) (1+b.val) (1+c.val) := by
  decide +kernel

theorem freePoints (b : Nat) (valid : 2 ≤ b ∧ b ≤ 5) :
    (b ≤ 3 → 3 ≤ (5-b)*(b-1)) ∧ (3 ≤ b → 1+4*b+(6-b)*(5-b) ≤ 21) := by
  have : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem rankTwentyOne (q h k c t w : Nat)
    (large : 3 ≤ q) (shifts : h ≤ q)
    (rank : 20 ≤ k+2*q+h) (checks : c+5*q+h+k ≤ 38)
    (budget : w+h ≤ 22+k) (bound : 12 ≤ (c+2)*t)
    (support : 12+(k-2)*t ≤ w)
    (basis : c = 0 → 8*k ≤ w)
    (single : c = 1 → 4*(k+1) ≤ w)
    (seven : c = 2 → 5 ≤ k → 12+3+8+4*(k-5) ≤ w) :
    (q = 3 ∧ t = 2 ∧ 4 ≤ c ∧ c ≤ 9 ∧ w = 2*k+8 ∧ k+h = 14) ∨
    (q = 4 ∧ t = 2 ∧ 4 ≤ c ∧ c ≤ 6 ∧ 2*k+8 ≤ w ∧ w ≤ 2*k+10) ∨
    (q = 5 ∧ t = 3 ∧ c = 3 ∧ ((k = 5 ∧ 21 ≤ w ∧ w ≤ 22) ∨
      (k = 6 ∧ w = 24))) ∨
    (q = 6 ∧ c = 0 ∧ h = 6 ∧ k = 2 ∧ 16 ≤ w ∧ w ≤ 18) := by
  have := Nat.mul_le_mul_right t (show c+2 ≤ 11 by omega)
  have := Nat.mul_le_mul_left (k-2) (show 2 ≤ t by omega)
  by_cases h6 : q = 6
  · right; right; right; omega
  by_cases h5 : q = 5
  · right; right; left
    have := Nat.mul_le_mul_right t (show c+2 ≤ 5 by omega)
    have := Nat.mul_le_mul_left (k-2) (show 3 ≤ t by omega)
    have ht : t ≤ 3 := by
      apply Classical.byContradiction; intro hh
      have := Nat.mul_le_mul_left (k-2) (show 4 ≤ t by omega)
      omega
    omega
  have ht : t ≤ 2 := by
    apply Classical.byContradiction; intro h
    have := Nat.mul_le_mul_left (k-2) (show 3 ≤ t by omega)
    omega
  have := Nat.mul_le_mul_left (c+2) ht
  by_cases h3 : q = 3
  · left; omega
  · right; left; omega

#print axioms rankEleven
#print axioms rootLength
#print axioms pencilBound
#print axioms rankSixteen
#print axioms disjointPairs
#print axioms sharedMark
#print axioms fourLists
#print axioms freePoints
#print axioms rankTwentyOne
end AJT.Polar
