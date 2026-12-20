import Std

/-!
Integer restrictions for the projection argument over the field with
five elements. This checks the finite arithmetic and the final numerical certificate steps. The
geometric interpretation, the cohomological input and the arc argument
are separate.
-/

namespace AJT.Pivots

structure Case where
  n : Nat
  b : Nat
  distance : Nat
  pencil : Nat

abbrev Row := Nat × Nat × Nat

/-- The common upper bounds on the first two support sizes, and the
further tests obtained using seven vectors in a plane. -/
def allowed (T : Case) (k c w r u : Nat) : Bool :=
  let plane := decide (5 ≤ k ∧ 2 ≤ c)
  let t := if plane then (T.distance + 1 - ((c-2)*u+2*r))/2 else 0
  decide (T.distance ≤ (c+1)*r ∧ T.pencil ≤ (c+2)*r ∧
    T.distance + (k-1)*r + (k-4)*t ≤ w ∧
    T.pencil + (k-2)*r + (k-4)*t ≤ w) &&
    (!plane || decide (T.distance ≤ (c-2)*u + 3*r ∧
      T.distance + 3*u + (k-3)*r + (k-5)*t ≤ w))

def possible (T : Case) (q h a : Nat) : Bool :=
  let m := 2*T.n + T.b
  let k := T.n - a
  let w := m - a - h
  let f := 5 + 5*q + h
  let c := m - f - k
  if T.n ≤ a ∨ m < f + k then false
  else if k = 1 then decide (T.distance ≤ w)
  else (List.range (w / (k-1))).any fun i =>
    (List.range (i+1)).any fun j => allowed T k c w (i+1) (j+1)

def candidates (T : Case) : List Row :=
  let m := 2*T.n + T.b
  ((List.range (m/5)).drop 3).flatMap fun q =>
    (List.range (q+1)).flatMap fun h =>
      ((List.range (1+2*q+h)).map (· + 1)).filterMap fun a =>
        if possible T q h a then some (q,h,a) else none

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem orderTwentyThree :
    candidates ⟨23,0,8,12⟩ =
      [(3,0,7),(3,1,8),(3,2,9),(3,3,10),
       (4,0,8),(4,0,9),(4,1,9),(4,1,10),(4,2,10),(4,2,11),
       (4,3,11),(4,3,12),(4,4,12),(4,4,13),
       (5,0,11),(5,1,12),(5,2,13),(5,3,14),(5,4,15),(5,5,16),
       (6,6,19)] := by decide +kernel

/-- Outer columns in the three-shift case have at least k+10 directions. -/
theorem three (k c r : Nat) (dim : 2 ≤ k)
    (low : 12 ≤ (c+2)*r) (bound : 12+(k-2)*r ≤ 2*k+7) :
    10 ≤ c := by
  by_cases cap : r ≤ 1
  · have := Nat.mul_le_mul_left (c+2) cap
    omega
  · have := Nat.mul_le_mul_left (k-2) (show 2 ≤ r by omega)
    omega

/-- Count the repeated direction savings and the rank after solving
all large groups and all but one of the remaining doubles. -/
theorem residual (s t g k b e j : Nat)
    (unit : s + b = 20) (directions : s+t+g=k+10)
    (large : g ≤ e) (slack : 3 ≤ b ∧ b+e ≤ 7)
    (dim : 13 ≤ k) (savings : j = b-4) :
    2*b ≤ t+4 ∧ j+1 ≤ t ∧
    ((b = 3 ∧ k-g-(t-j-1) = 8 ∧ s+j+2 = 19) ∨
     (4 ≤ b ∧ k-g-(t-j-1) = 7 ∧ s+j+2 = 18)) := by omega

/-- The numerical bound on the sum over five coordinates of the
contributions from rows of weight below six on the doubles. -/
def contribution (r : Nat) := if r = 0 then 0 else max 2 r

theorem coincidences (a b c d e : Nat) (h : a+b+c+d+e ≤ 6) :
    contribution a + contribution b + contribution c + contribution d +
      contribution e ≤ 10 := by
  unfold contribution
  repeat' split
  all_goals omega

theorem target (r : Nat) (few : r ≤ 5) :
    2*(r-3)+(5-r) < 6 := by omega

/-- Final arithmetic from the orbit residuals. Their computation, the
Fourier interpretation and exhaustiveness are external to this file. -/
theorem five :
    (1276926134721680634405024 : Int) - (5^7-1)*3533901467676522568 -
      971831475628717926303744 = 29012140832202058998848 ∧
    (92 : Int)*4*5^7*10^15 < 29012140832202058998848 := by decide +kernel

theorem six :
    (817828874272134112527872 : Int) + (5^7-1)*3094409098874418047 -
      938397335407580425319424 = 121179155305018722712276 ∧
    (387 : Int)*4*5^7*10^15 < 121179155305018722712276 := by decide +kernel

#print axioms orderTwentyThree
#print axioms three
#print axioms residual
#print axioms coincidences
#print axioms target
#print axioms five
#print axioms six

end AJT.Pivots


/-! Numerical steps in the extra-form reduction.  No geometric or
cohomological hypothesis is declared as an axiom. -/
namespace AJT.Extra

/-- The two support bounds force either the four plane fibres
or the final rank-two quotient. -/
theorem stage (q h a k c w r : Nat)
    (ql : 2 ≤ q) (hl : h ≤ q)
    (al : a ≤ 1 + 2*q + h) (rank : k + a = 18)
    (length : c + k + 5*q + h = 32)
    (total : w + a + h = 37)
    (first : c = 0 → 8*k ≤ w)
    (width : 12 ≤ (c+2)*r)
    (weight : 12 + (k-2)*r ≤ w) :
    (q = 3 ∧ h ≤ 3 ∧ a = 7+h ∧ c = 6 ∧ k+h = 11 ∧
      r = 2 ∧ w + 2*h = 30) ∨
    (q = 5 ∧ h = 5 ∧ a = 16 ∧ c = 0 ∧ k = 2 ∧ w = 16) := by
  by_cases small : r ≤ 1
  · have := Nat.mul_le_mul_left (c+2) small
    omega
  by_cases two : r = 2
  · subst r
    omega
  · have := Nat.mul_le_mul_left (k-2) (show 3 ≤ r by omega)
    omega

/-- If the eighth sorted weight is two and the first eight sum
to twelve, exactly four of them are one. -/
theorem units (x y : Nat) (count : x+y = 8) (weight : x+2*y = 12) :
    x = 4 ∧ y = 4 := by omega

/-- Equality excludes any further costs.  Each shift uses at least
one degree and gains one extra rank. -/
theorem equality (ext ordinary shiftDrop paid absorbed excess : Nat)
    (eh : ext ≤ 5) (oh : ordinary + shiftDrop ≤ 5)
    (sh : 5 ≤ shiftDrop)
    (rh : 1 + ext + ordinary + shiftDrop + 5 = 16)
    (ph : 2 ≤ paid) (dh : 5 + paid + excess ≤ 7)
    (ih : 1 + ext + 15 + absorbed ≤ 21) :
    ext = 5 ∧ ordinary = 0 ∧ shiftDrop = 5 ∧ paid = 2 ∧
      absorbed = 0 ∧ excess = 0 := by omega

theorem penultimate (size wt : Nat) (length : size = 17 ∨ size = 19)
    (support : 12 + wt ≤ size) (pivot : wt = 1 ∨ wt = 8) :
    wt = 1 := by omega

theorem conditional : 4*11 < 45 := by decide +kernel

#print axioms stage
#print axioms units
#print axioms equality
#print axioms penultimate
#print axioms conditional
end AJT.Extra
