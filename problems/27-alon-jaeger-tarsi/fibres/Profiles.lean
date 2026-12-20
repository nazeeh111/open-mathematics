import Std

/-!
Integer restrictions for the projection argument over the field with
five elements. This checks the finite arithmetic table only. The
geometric interpretation, the cohomological input and the arc argument
are separate.
-/

namespace AJT.Fibres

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
  ((List.range (m/5)).drop 2).flatMap fun q =>
    (List.range (q+1)).flatMap fun h =>
      ((List.range (1+2*q+h)).map (· + 1)).filterMap fun a =>
        if possible T q h a then some (q,h,a) else none

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem orderTwentyTwo :
    candidates ⟨22,0,8,12⟩ =
      [(2,0,3),(2,0,4),(2,0,5),(2,1,4),(2,1,5),(2,1,6),
       (2,2,5),(2,2,6),(2,2,7),(4,0,8),(4,0,9),(4,1,9),(4,1,10),
       (4,2,10),(4,2,11),(4,3,11),(4,3,12),(4,4,12),(4,4,13)] := by
  decide +kernel

/-- Four copies of either maximum fraction sum to less than one. -/
theorem fourRatios : 4*504 < 2360 ∧ 4*503 < 2361 := by decide +kernel

/-- The bᵢ count violations of four separate exclusions. -/
theorem fourExclusions (total b₁ b₂ b₃ b₄ : Nat)
    (h₁ : 4*b₁ < total) (h₂ : 4*b₂ < total)
    (h₃ : 4*b₃ < total) (h₄ : 4*b₄ < total) :
    b₁ + b₂ + b₃ + b₄ < total := by omega

/-- The second-moment majorant after replacing both Fourier
magnitudes by the rational upper bounds in the paper. -/
theorem momentMajorant : ∀ r t : Fin 11, 7 ≤ r.val+t.val → r.val+t.val ≤ 10 →
    10000*(54^r.val * 21^t.val + 54^t.val * 21^r.val) ≤
      (10+3*(r.val - t.val + (t.val - r.val))^2)*100^(r.val+t.val) := by
  decide +kernel

theorem denominator : 120*(54^8+21^8) < 100^8 := by decide +kernel

/-- Bounds on the weight at c+2 using the first pencil and tail. -/
theorem stepSize (d c p : Nat) (large : 15 ≤ d)
    (low : 5 ≤ c) (high : c ≤ 6)
    (lower : 12 ≤ (c+2)*p) (upper : 12+(d-(c+2))*p ≤ 2*d-2) :
    p = 2 := by
  have lp : 12 ≤ 8*p := Nat.le_trans lower (Nat.mul_le_mul_right p (by omega))
  by_cases h : p = 2
  · exact h
  have t := Nat.mul_le_mul_left (d-(c+2)) (show 3 ≤ p by omega)
  omega

/-- Count unit positions and the excess over two in the last rows. -/
theorem tailShape (c ones extra : Nat) (clow : 5 ≤ c) (chigh : c ≤ 6)
    (pencil : 12+ones ≤ 2*(c+2))
    (total : ones+3 = c+extra) :
    (c=5 ∧ ones=2 ∧ extra=0) ∨
    (c=6 ∧ ((ones=3 ∧ extra=0) ∨ (ones=4 ∧ extra=1))) := by omega

#print axioms momentMajorant
#print axioms denominator
#print axioms stepSize
#print axioms tailShape
#print axioms orderTwentyTwo
#print axioms fourRatios
#print axioms fourExclusions

end AJT.Fibres
