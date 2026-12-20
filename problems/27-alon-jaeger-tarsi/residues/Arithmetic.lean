import Std

/-!
Arithmetic for the two slack exclusions. These proofs concern the explicit
integers and the finite field sums below. The coding-theoretic deductions,
cohomology calculations and geometric interpretations are separate.
-/

namespace AJT.Residues

def lastBound (a b c : Int) : Int :=
  250948059032716942114 - (5^12-1)*685784974460 - 5^5*17702460116397974
  - a*338324745480276800 - b*272516091754910944 - c*1061857299821954304

theorem lowerBounds :
    lastBound 25 0 12 = 6999493339614438676 ∧
    lastBound 5 40 4 = 11360202977599171348 ∧
    lastBound 1 20 0 = 22411252993906314644 ∧
    (222684259086104987384 : Int) - (5^12-1)*805752610916 =
      25967313867443535800 := by decide +kernel

theorem positive (a b c : Int)
    (limits : (a ≤ 25 ∧ b ≤ 0 ∧ c ≤ 12) ∨
              (a ≤ 5 ∧ b ≤ 40 ∧ c ≤ 4) ∨
              (a ≤ 1 ∧ b ≤ 20 ∧ c ≤ 0)) :
    0 < lastBound a b c := by
  unfold lastBound
  omega

theorem terminal (q h a k c w t : Nat)
    (order : 2 ≤ q) (shifts : h ≤ q)
    (inside : a ≤ 1 + 2*q + h)
    (dimension : k + a = 14) (spans : 1 ≤ k)
    (directions : c+k+5*q+h = 25) (positions : w+a+h = 30)
    (distance : c = 0 → 8*k ≤ w)
    (pencil : 2 ≤ k → 12 ≤ (c+2)*t ∧ 12+(k-2)*t ≤ w) :
    q = 4 ∧ h = 4 ∧ a = 13 ∧ k = 1 ∧ c = 0 := by
  have : q ≤ 4 := by omega
  by_cases small : k = 1
  · omega
  obtain ⟨lo,hi⟩ := pencil (by omega)
  by_cases first : q = 2
  · have m := Nat.mul_le_mul_right t (show c+2 ≤ 8 by omega)
    have := Nat.mul_le_mul_left (k-2) (show 2 ≤ t by omega)
    omega
  by_cases second : q = 3
  · have m := Nat.mul_le_mul_right t (show c+2 ≤ 5 by omega)
    have := Nat.mul_le_mul_left (k-2) (show 3 ≤ t by omega)
    omega
  have := distance (by omega)
  omega

theorem noPayment (r n h x u : Nat) (remaining : h ≤ 4)
    (rank : r = 1+2*h+x) (ambient : 3 ≤ r)
    (weight : n ≤ 13+3*h+x) (support : u+10+(r-1) ≤ n) :
    u < 8 := by omega

/-- Sum the products of the entries in a 3 × 3 array of zero row
and column sums. The top left square is x, y, z, w in row order.
The first exponent is lowered once and one exponent is then lowered
again, at position (1,1), (1,2) or (2,2), respectively. -/
def term (x y z w : Nat) : Nat × Nat × Nat :=
  let a := (10-x-y)%5
  let b := (10-z-w)%5
  let c := (10-x-z)%5
  let d := (10-y-w)%5
  let e := (x+y+z+w)%5
  let common := (a*b*c*d*e*z)^2*y*w
  (common*y*w, common*x*w, common*x*y)

def add (s t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (s.1+t.1, s.2.1+t.2.1, s.2.2+t.2.2)

def over (f : Nat → Nat × Nat × Nat) : Nat × Nat × Nat :=
  add (f 0) (add (f 1) (add (f 2) (add (f 3) (f 4))))

def sums : Nat × Nat × Nat :=
  let t := over (fun x => over (fun y => over (fun z => over (term x y z))))
  (t.1%5, t.2.1%5, t.2.2%5)

set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid : sums = (3,0,1) := by decide +kernel

#print axioms lowerBounds
#print axioms positive
#print axioms terminal
#print axioms noPayment
#print axioms grid

end AJT.Residues

namespace AJT.Residues

def imageRank (t : Nat) : Nat :=
  t*(t+1)/2 - if t%5 = 3 then 1 else 0

def cap (r : Nat) : Nat :=
  if r = 15 then 40 else 2*r+5

/-- Numerical consequence of the symmetric square rank bound. -/
theorem rankTable :
    ∀ r t : Fin 16, 8 ≤ r.val → t.val ≤ r.val →
      2*r.val ≤ t.val+16 →
      imageRank t.val + 3*(r.val-t.val) ≤ cap r.val →
      (r.val = 8 ∧ t.val = 2) ∨ (r.val = 8 ∧ t.val = 3) ∨
      (r.val = 9 ∧ t.val = 3) := by decide +kernel

/-- A component of rank p≥3 uses at least p-2 additional terms.
Thus a component with at most one additional term contributes
at most three dimensions beyond those covered by the special labels. -/
theorem lastCount (r t m e : Nat)
    (lower : 8 ≤ r) (upper : r ≤ 15)
    (form : t ≤ r) (restricted : 2*r ≤ t+16)
    (size : 21+m ≤ cap r)
    (cost : imageRank t + 3*(r-t) + e ≤ 21+m)
    (coverage : r-t ≤ 2*m+1+3*e) : False := by
  have tr := rankTable ⟨r,by omega⟩ ⟨t,by omega⟩ lower form restricted (by
    change imageRank t + 3*(r-t) ≤ cap r
    omega)
  change (r = 8 ∧ t = 2) ∨ (r = 8 ∧ t = 3) ∨ (r = 9 ∧ t = 3) at tr
  rcases tr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [cap, imageRank] at size cost <;> omega

#print axioms rankTable
#print axioms lastCount

end AJT.Residues
