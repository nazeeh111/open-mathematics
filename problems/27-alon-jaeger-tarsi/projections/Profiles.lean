import Std

/-!
Integer restrictions for the projection argument over the field with
five elements. This checks the finite arithmetic table only. The
geometric interpretation, the cohomological input and the arc argument
are separate.
-/

namespace AJT.Projections

structure Case where
  n : Nat
  b : Nat
  distance : Nat
  pencil : Nat

abbrev Row := Nat × Nat × Nat

/-- The common upper bounds on the first two support sizes, and the
two further tests obtained using seven vectors in a plane. -/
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
  ((List.range (m/5)).drop 2).flatMap fun q =>
    (List.range (q+1)).flatMap fun h =>
      ((List.range (1+2*q+h)).map (· + 1)).filterMap fun a =>
        if possible T q h a then some (q,h,a) else none

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem surplusTwo :
    candidates ⟨13,2,8,10⟩ = [(3,2,9),(3,3,10)] := by decide +kernel

theorem extraSixteen :
    candidates ⟨16,1,9,11⟩ = [] := by decide +kernel

theorem extraSeventeen :
    candidates ⟨17,1,9,11⟩ = [(4,4,13)] := by decide +kernel

theorem orderEighteen :
    candidates ⟨18,0,9,11⟩ = [] := by decide +kernel

theorem orderNineteen :
    candidates ⟨19,0,9,11⟩ = [(2,0,5),(2,1,6),(2,2,7)] := by decide +kernel

theorem orderTwenty :
    candidates ⟨20,0,9,12⟩ = [(2,0,5),(2,1,6),(2,2,7)] := by decide +kernel

#print axioms surplusTwo
#print axioms extraSixteen
#print axioms extraSeventeen
#print axioms orderEighteen
#print axioms orderNineteen
#print axioms orderTwenty

end AJT.Projections
