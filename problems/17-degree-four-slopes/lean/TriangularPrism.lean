import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/TriangularPrism.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.TriangularPrism

abbrev Vertex := Fin 6
abbrev Point (F : Type) := F × F

def index (i : Vertex) : Nat := if i.val = 5 then 6 else i.val

@[simp] private theorem index_0 : index 0 = 0 := rfl
@[simp] private theorem index_1 : index 1 = 1 := rfl
@[simp] private theorem index_2 : index 2 = 2 := rfl
@[simp] private theorem index_3 : index 3 = 3 := rfl
@[simp] private theorem index_4 : index 4 = 4 := rfl
@[simp] private theorem index_5 : index 5 = 6 := rfl

def parameter {F : Type} [NatCast F] (i : Vertex) : F := (index i : F)

def reference {F : Type} [Field F] (i : Vertex) : Point F :=
  (parameter i, parameter i * parameter i)

def edges : List (Vertex × Vertex) :=
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]

def degree (v : Vertex) : Nat :=
  (edges.filter fun (i, j) => i == v || j == v).length

/-- All six vertices are cubic terminals of the quartic degree budget. -/
theorem degree_three : ∀ v : Vertex, degree v = 3 := by decide +kernel

/-- Each edge is parallel to its chord of the reference parabola. -/
def Preserves {F : Type} [Field F] (p : Vertex → Point F) : Prop :=
  ∀ i j, (i, j) ∈ edges →
    (p j).2 - (p i).2 = (parameter i + parameter j) * ((p j).1 - (p i).1)

variable {F : Type} [Field F]

/-- The prescribed directions of the prism force a single translation
and scale for all six vertices. A zero scale is the collapsed solution. -/
theorem rigidity (hTwo : (2 : F) ≠ 0) (p : Vertex → Point F) :
    Preserves p ↔ ∃ z : Point F, ∃ t : F, ∀ i, p i = z + t • reference i := by
  constructor
  · intro h
    have h01 : (p 1).2 - (p 0).2 = (p 1).1 - (p 0).1 := by
      have hp := h 0 1 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h02 : (p 2).2 - (p 0).2 = 2 * ((p 2).1 - (p 0).1) := by
      have hp := h 0 2 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h12 : (p 2).2 - (p 1).2 = 3 * ((p 2).1 - (p 1).1) := by
      have hp := h 1 2 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h34 : (p 4).2 - (p 3).2 = 7 * ((p 4).1 - (p 3).1) := by
      have hp := h 3 4 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h35 : (p 5).2 - (p 3).2 = 9 * ((p 5).1 - (p 3).1) := by
      have hp := h 3 5 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h45 : (p 5).2 - (p 4).2 = 10 * ((p 5).1 - (p 4).1) := by
      have hp := h 4 5 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h03 : (p 3).2 - (p 0).2 = 3 * ((p 3).1 - (p 0).1) := by
      have hp := h 0 3 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h14 : (p 4).2 - (p 1).2 = 5 * ((p 4).1 - (p 1).1) := by
      have hp := h 1 4 (by decide)
      norm_num [parameter] at hp
      exact hp
    have h25 : (p 5).2 - (p 2).2 = 8 * ((p 5).1 - (p 2).1) := by
      have hp := h 2 5 (by decide)
      norm_num [parameter] at hp
      exact hp
    let t := (p 1).1 - (p 0).1
    let s := (p 4).1 - (p 3).1
    have hx2 : (p 2).1 = (p 0).1 + 2 * t := by
      dsimp [t]
      linear_combination h02 - h12 - h01
    have hx5' : (p 5).1 = (p 3).1 + 3 * s := by
      dsimp [s]
      linear_combination h35 - h45 - h34
    have hrel1 : (p 3).1 - (p 0).1 - s - 2 * t = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hTwo
      dsimp [t, s]
      linear_combination -h14 + h03 + h34 - h01
    have hrel2 : -5 * ((p 3).1 - (p 0).1) + 3 * s + 12 * t = 0 := by
      linear_combination h25 - h03 - h35 + h02 - hx5' - 6 * hx2
    have hst : s = t := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_left hTwo
      linear_combination -hrel2 - 5 * hrel1
    have hx1 : (p 1).1 = (p 0).1 + t := by
      dsimp [t]
      ring
    have hx3 : (p 3).1 = (p 0).1 + 3 * t := by
      linear_combination hrel1 + hst
    have hx4 : (p 4).1 = (p 0).1 + 4 * t := by
      have h' : (p 4).1 = (p 3).1 + s := by dsimp [s]; ring
      linear_combination h' + hx3 + hst
    have hx5 : (p 5).1 = (p 0).1 + 6 * t := by
      linear_combination hx5' + hx3 + 3 * hst
    have hy1 : (p 1).2 = (p 0).2 + t := by
      linear_combination h01 + hx1
    have hy2 : (p 2).2 = (p 0).2 + 4 * t := by
      linear_combination h02 + 2 * hx2
    have hy3 : (p 3).2 = (p 0).2 + 9 * t := by
      linear_combination h03 + 3 * hx3
    have hy4 : (p 4).2 = (p 0).2 + 16 * t := by
      linear_combination h34 + hy3 + 7 * hx4 - 7 * hx3
    have hy5 : (p 5).2 = (p 0).2 + 36 * t := by
      linear_combination h35 + hy3 + 9 * hx5 - 9 * hx3
    refine ⟨p 0, t, ?_⟩
    intro i
    apply Prod.ext
    · change (p i).1 = (p 0).1 + t * parameter i
      fin_cases i <;> norm_num [parameter, index] <;>
        first
        | exact hx1
        | simpa only [mul_comm] using hx2
        | simpa only [mul_comm] using hx3
        | simpa only [mul_comm] using hx4
        | simpa only [mul_comm] using hx5
    · change (p i).2 = (p 0).2 + t * (parameter i * parameter i)
      fin_cases i <;> norm_num [parameter, index] <;>
        first
        | exact hy1
        | simpa only [mul_comm] using hy2
        | simpa only [mul_comm] using hy3
        | simpa only [mul_comm] using hy4
        | simpa only [mul_comm] using hy5
  · rintro ⟨z, t, hp⟩ i j _
    rw [hp i, hp j]
    change (z.2 + t * (parameter j * parameter j)) -
        (z.2 + t * (parameter i * parameter i)) =
      (parameter i + parameter j) * ((z.1 + t * parameter j) - (z.1 + t * parameter i))
    ring

def det (a b : Point F) : F := a.1 * b.2 - a.2 * b.1

theorem reference_det (i j k : Vertex) :
    det (reference (F := F) j - reference i) (reference k - reference i) =
      (parameter j - parameter i) * (parameter k - parameter i) * (parameter k - parameter j) := by
  change (parameter j - parameter i) *
      (parameter k * parameter k - parameter i * parameter i) -
    (parameter j * parameter j - parameter i * parameter i) * (parameter k - parameter i) = _
  ring

private theorem index_injective : Function.Injective index := by decide +kernel

private theorem parameter_sub_ne_zero [CharZero F] (i j : Vertex) (h : i ≠ j) :
    (parameter i : F) - parameter j ≠ 0 := by
  intro hz
  exact h (index_injective (Nat.cast_inj.mp (sub_eq_zero.mp hz)))

/-- The slope equation in Preserves is exactly parallelism with the
reference chord for every distinct pair of vertices. -/
theorem parallel_reference_iff [CharZero F] (p : Vertex → Point F) (i j : Vertex)
    (hij : i ≠ j) :
    det (reference j - reference i) (p j - p i) = 0 ↔
      (p j).2 - (p i).2 = (parameter i + parameter j) * ((p j).1 - (p i).1) := by
  have factor : det (reference j - reference i) (p j - p i) =
      (parameter j - parameter i) *
        ((p j).2 - (p i).2 - (parameter i + parameter j) * ((p j).1 - (p i).1)) := by
    change (parameter j - parameter i) * ((p j).2 - (p i).2) -
        (parameter j * parameter j - parameter i * parameter i) * ((p j).1 - (p i).1) = _
    ring
  rw [factor, mul_eq_zero]
  simp [parameter_sub_ne_zero (F := F) j i hij.symm, sub_eq_zero]

/-- Over characteristic zero no three reference vertices are collinear,
so the reference placement has clear edge interiors. -/
theorem reference_no_collinear_triple [CharZero F] (i j k : Vertex)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det (reference (F := F) j - reference i) (reference k - reference i) ≠ 0 := by
  rw [reference_det]
  exact mul_ne_zero (mul_ne_zero (parameter_sub_ne_zero j i hij.symm)
    (parameter_sub_ne_zero k i hik.symm)) (parameter_sub_ne_zero k j hjk.symm)

end DegreeFourSlopes.TriangularPrism

#print axioms DegreeFourSlopes.TriangularPrism.degree_three
#print axioms DegreeFourSlopes.TriangularPrism.rigidity
#print axioms DegreeFourSlopes.TriangularPrism.parallel_reference_iff
#print axioms DegreeFourSlopes.TriangularPrism.reference_no_collinear_triple
