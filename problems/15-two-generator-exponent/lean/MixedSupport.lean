import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases

namespace MixedSupport

/-- Integral coordinates for one fixed basis vector and a family of
four-element orbits. In the application the index set is finite. -/
abbrev Coordinates (ι : Type*) := Option (ι × Fin 4) → ℤ

def fixedVector {ι : Type*} : Coordinates ι
  | none => 1
  | some _ => 0

def shift {ι : Type*} (x : Coordinates ι) : Coordinates ι
  | none => x none
  | some (i,j) => x (some (i,j+1))

def norm {ι : Type*} (x : Coordinates ι) : Coordinates ι :=
  x + shift x + shift (shift x) + shift (shift (shift x))

private theorem norm_fixed {ι : Type*} (x : Coordinates ι) :
    norm x none = 4 * x none := by
  change x none + x none + x none + x none = _
  omega

private theorem norm_orbit {ι : Type*} (x : Coordinates ι) (i : ι) (j : Fin 4) :
    norm x (some (i,j)) =
      x (some (i,0)) + x (some (i,1)) + x (some (i,2)) + x (some (i,3)) := by
  change x (some (i,j)) + x (some (i,j+1)) +
    x (some (i,j+1+1)) + x (some (i,j+1+1+1)) = _
  fin_cases j <;> dsimp <;> omega

/-- If a norm plus an arbitrary fixed-line term is twice y, take a single
representative per regular orbit to write y as a norm plus its fixed entry.
The fixed entry satisfies the exact integral doubling equation. -/
theorem half_offset_norm {ι : Type*} (b y : Coordinates ι) (n : ℤ)
    (evenRow : n • (fixedVector : Coordinates ι) + norm b = (2 : ℤ) • y) :
    2 * y none = n + 4 * b none ∧
    ∃ d : Coordinates ι, y = (y none) • (fixedVector : Coordinates ι) + norm d := by
  have fixed := congrFun evenRow none
  change n * 1 + norm b none = 2 * y none at fixed
  rw [norm_fixed, mul_one] at fixed
  refine ⟨fixed.symm, ?_⟩
  let d : Coordinates ι := fun idx => match idx with
    | none => 0
    | some (i,j) => if j = 0 then y (some (i,0)) else 0
  refine ⟨d, ?_⟩
  funext idx
  rcases idx with _ | ⟨i,j⟩
  · change y none = y none * 1 + norm d none
    simp [norm_fixed, d]
  · have at_j := congrFun evenRow (some (i,j))
    have at_zero := congrFun evenRow (some (i,0))
    change n * 0 + norm b (some (i,j)) = 2 * y (some (i,j)) at at_j
    change n * 0 + norm b (some (i,0)) = 2 * y (some (i,0)) at at_zero
    rw [norm_orbit] at at_j at_zero
    change y (some (i,j)) = y none * 0 + norm d (some (i,j))
    simp [norm_orbit, d]
    omega

/-- Consequently any additive quotient killing the fixed vector and the
norm images also kills the half of such an even row. -/
theorem half_row_maps_to_zero {ι W : Type*} [AddCommGroup W] (f : Coordinates ι →+ W)
    (fixedKilled : f fixedVector = 0) (normKilled : ∀ d, f (norm d) = 0)
    (b y : Coordinates ι) (n : ℤ)
    (evenRow : n • (fixedVector : Coordinates ι) + norm b = (2 : ℤ) • y) : f y = 0 := by
  obtain ⟨d, hd⟩ := (half_offset_norm b y n evenRow).2
  calc
    f y = f ((y none) • (fixedVector : Coordinates ι) + norm d) := congrArg f hd
    _ = 0 := by simp [map_zsmul, fixedKilled, normKilled, zsmul_zero]

/-- In an integral permutation lattice, invariance of an even row implies
invariance of its half. This holds for permutations of every cycle length. -/
theorem half_invariant {α : Type*} (σ : α → α) (y : α → ℤ)
    (invariant : ∀ i, 2 * y (σ i) = 2 * y i) : ∀ i, y (σ i) = y i := by
  intro i
  have h := invariant i
  omega

/-- Schreier coordinates for an involution: one fixed line, and a pair
of coordinates for every regular orbit. -/
abbrev PairCoordinates (ι : Type*) := Option (ι × Bool) → ℤ

def pairShift {ι : Type*} : Option (ι × Bool) → Option (ι × Bool)
  | none => none
  | some (i,b) => some (i,!b)

def pairFixed {ι : Type*} : PairCoordinates ι
  | none => 1
  | some _ => 0

def pairNorm {ι : Type*} (d : PairCoordinates ι) : PairCoordinates ι :=
  fun i => d i + d (pairShift i)

/-- The half of any even involution-invariant row splits into its fixed
coordinate and a norm. No choice of norm expression for the input is needed. -/
theorem half_pair_decomposition {ι : Type*} (y : PairCoordinates ι)
    (invariant : ∀ i, 2 * y (pairShift i) = 2 * y i) :
    ∃ d : PairCoordinates ι, y = y none • (pairFixed : PairCoordinates ι) + pairNorm d := by
  let d : PairCoordinates ι := fun idx => match idx with
    | some (i,false) => y (some (i,false))
    | _ => 0
  refine ⟨d, ?_⟩
  funext i
  rcases i with _ | ⟨i,b⟩
  · change y none = y none * 1 + (0 + 0)
    simp
  · have eqval := half_invariant pairShift y invariant (some (i,false))
    change y (some (i,true)) = y (some (i,false)) at eqval
    change y (some (i,b)) = y none * 0 + (d (some (i,b)) + d (some (i,!b)))
    cases b <;> simp [d, eqval]

/-- The detector killing the fixed vector and the pair norms kills every
half obtained in the three-square argument. -/
theorem half_pair_maps_to_zero {ι W : Type*} [AddCommGroup W] (f : PairCoordinates ι →+ W)
    (fixedKilled : f pairFixed = 0) (normKilled : ∀ d, f (pairNorm d) = 0)
    (y : PairCoordinates ι) (invariant : ∀ i, 2 * y (pairShift i) = 2 * y i) :
    f y = 0 := by
  obtain ⟨d, hd⟩ := half_pair_decomposition y invariant
  calc
    f y = f (y none • (pairFixed : PairCoordinates ι) + pairNorm d) := congrArg f hd
    _ = 0 := by simp [map_zsmul, fixedKilled, normKilled, zsmul_zero]

#print axioms half_invariant
#print axioms half_pair_decomposition
#print axioms half_pair_maps_to_zero
#print axioms half_offset_norm
#print axioms half_row_maps_to_zero
end MixedSupport
