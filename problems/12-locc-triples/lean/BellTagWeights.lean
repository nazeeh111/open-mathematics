import Clifford

namespace LOCC.BellTagWeights

/-- The three Bloch equations with coordinates x,y,z and label weights
    l₀,lX,lZ. Their exact consequences require no nonnegativity premise. -/
theorem vanished_weights_of_two_components
    (x y z l₀ lX lZ : Int)
    (hx : x * (l₀ + lX - lZ) = 0)
    (hy : y * (l₀ - lX - lZ) = 0)
    (hz : z * (l₀ - lX + lZ) = 0) :
    ((x ≠ 0 ∧ y ≠ 0) → lX = 0) ∧
    ((x ≠ 0 ∧ z ≠ 0) → l₀ = 0) ∧
    ((y ≠ 0 ∧ z ≠ 0) → lZ = 0) := by
  have cx (nonzero : x ≠ 0) : l₀ + lX - lZ = 0 :=
    (Int.mul_eq_zero.mp hx).resolve_left nonzero
  have cy (nonzero : y ≠ 0) : l₀ - lX - lZ = 0 :=
    (Int.mul_eq_zero.mp hy).resolve_left nonzero
  have cz (nonzero : z ≠ 0) : l₀ - lX + lZ = 0 :=
    (Int.mul_eq_zero.mp hz).resolve_left nonzero
  refine ⟨fun ⟨nx, ny⟩ => ?_, fun ⟨nx, nz⟩ => ?_, fun ⟨ny, nz⟩ => ?_⟩
  · have := cx nx
    have := cy ny
    omega
  · have := cx nx
    have := cz nz
    omega
  · have := cy ny
    have := cz nz
    omega

/-- If all labels survive, at most one of the Bloch coordinates is nonzero. -/
theorem axis_of_nonzero_weights
    (x y z l₀ lX lZ : Int)
    (hx : x * (l₀ + lX - lZ) = 0) (hy : y * (l₀ - lX - lZ) = 0)
    (hz : z * (l₀ - lX + lZ) = 0)
    (alive₀ : l₀ ≠ 0) (aliveX : lX ≠ 0) (aliveZ : lZ ≠ 0) :
    (y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0) := by
  obtain ⟨xy, xz, yz⟩ := vanished_weights_of_two_components x y z l₀ lX lZ hx hy hz
  by_cases nx : x = 0
  · by_cases ny : y = 0
    · exact Or.inr (Or.inr ⟨nx, ny⟩)
    · exact Or.inr (Or.inl ⟨nx, Classical.byContradiction (fun nz => aliveZ (yz ⟨ny,nz⟩))⟩)
  · exact Or.inl
      ⟨Classical.byContradiction (fun ny => aliveX (xy ⟨nx,ny⟩)),
       Classical.byContradiction (fun nz => alive₀ (xz ⟨nx,nz⟩))⟩

section ExteriorSquare

open LOCC.Clifford

/-- Skew matrix of a conjugate-Hodge-fixed two-form in the ordered
    complex basis. Its free upper entries are a₀₁,a₀₂,a₀₃. -/
def hodgeSkew (a b c : Gaussian) : Matrix 4 := fun i j =>
  if i = 0 then
    if j = 0 then (0, 0) else if j = 1 then a else if j = 2 then b else c
  else if i = 1 then
    if j = 0 then neg a else if j = 1 then (0, 0) else if j = 2 then conj c else neg (conj b)
  else if i = 2 then
    if j = 0 then neg b else if j = 1 then neg (conj c) else if j = 2 then (0, 0) else conj a
  else
    if j = 0 then neg c else if j = 1 then conj b else if j = 2 then neg (conj a) else (0, 0)

def normSq (a : Gaussian) : Int := a.1 * a.1 + a.2 * a.2

/-- The antilinear skew action preserves the first coordinate plane
    exactly when both mixed complex coefficients are zero. -/
theorem hodge_preserves_coordinate_plane_iff (a b c : Gaussian) :
    (hodgeSkew a b c 2 0 = (0, 0) ∧ hodgeSkew a b c 2 1 = (0, 0) ∧
     hodgeSkew a b c 3 0 = (0, 0) ∧ hodgeSkew a b c 3 1 = (0, 0)) ↔
      b = (0, 0) ∧ c = (0, 0) := by
  cases b
  cases c
  simp [hodgeSkew, neg, conj]
  exact fun hr hi _ _ => ⟨hr, hi⟩

/-- Composition of the antilinear Hodge action with itself is minus
    the squared norm times the identity. -/
theorem hodge_square (a b c : Gaussian) :
    ∀ i j : Fin 4,
      compose (hodgeSkew a b c) (fun k l => conj (hodgeSkew a b c k l)) i j =
        mul (-(normSq a + normSq b + normSq c), 0) (identity i j) := by
  intro i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    subst i <;> subst j <;>
    simp [compose, hodgeSkew, normSq, identity, conj, add, mul, neg,
      Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add] <;>
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

end ExteriorSquare

end LOCC.BellTagWeights
