import Mathlib.Tactic.LinearCombination

/-!
Coefficient comparisons used in the derivative argument in characteristic
five. Coefficients can belong to an arbitrary commutative ring.
-/
namespace AJT.Columns
variable {R : Type} [CommRing R]

/-- The six arrays indexed by the permutations of (4,2,1)
and the three auxiliary entries at permutations of (3,3,1). -/
theorem antisymmetric (h5 : (5 : R) = 0)
    (a b c d e f x y z : R)
    (ab : a + b = 0) (cd : c + d = 0) (ef : e + f = 0)
    (ax : a + x = 0) (cx : c + x = 0)
    (by' : b + y = 0) (ey : e + y = 0)
    (dz : d + z = 0) (fz : f + z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have ha : a = 0 := by
    linear_combination 3*(ab + cd - ef + ax - cx - by' + ey - dz + fz) - a*h5
  have hb : b = 0 := by linear_combination ab - ha
  have hx : x = 0 := by linear_combination ax - ha
  have hy : y = 0 := by linear_combination by' - hb
  have hc : c = 0 := by linear_combination cx - hx
  have hd : d = 0 := by linear_combination cd - hc
  have he : e = 0 := by linear_combination ey - hy
  have hf : f = 0 := by linear_combination ef - he
  have hz : z = 0 := by linear_combination dz - hd
  exact ⟨ha,hb,hc,hd,he,hf,hx,hy,hz⟩

/-- If (x+y)G has only fourth powers and G has a derivative
vanishing in a direction normalized by α+β=1, then G vanishes.
The statement holds for polynomials in the remaining variables too. -/
theorem noMixed (h5 : (5 : R) = 0) (a b c d α β : R)
    (ab : a + b = 0) (bc : b + c = 0) (cd : c + d = 0)
    (dir : α + β = 1)
    (hx : 3 * α * a + β * b = 0) (hy : 2 * α * b + 2 * β * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have t : 3 * α * a - β * a = 0 := by linear_combination hx - β*ab
  have u : 2 * β * a - 2 * α * a = 0 := by
    linear_combination hy - 2*α*ab - 2*β*(bc-ab)
  have h : α * a = 0 := by linear_combination a*α*h5 - 2*t - u
  have a0 : a = 0 := by linear_combination 4*h - t - a*dir
  have b0 : b = 0 := by linear_combination ab - a0
  have c0 : c = 0 := by linear_combination bc - b0
  exact ⟨a0,b0,c0,by linear_combination cd - c0⟩

#print axioms antisymmetric
#print axioms noMixed
end AJT.Columns
