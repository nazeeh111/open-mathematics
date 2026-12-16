import GridReduction
import SeamImage
import WordCheck

/-! The reduction in the original three-row input model. -/
namespace ThreeRows
open Columns Stamps Encoding

variable {t l : Nat}

/-- Width of the MV assignment produced from a formula, reserving a test
for each of the two signs of every variable. -/
def ncols (φ : Formula t l) := columns (program φ)

/-- The output contains one Boolean per internal edge. -/
def reduce (φ : Formula t l) : MapFolding.Assignment (ncols φ) :=
  assignment (program φ)

theorem size_bound (φ : Formula t l) :
    (10*t + 1 + 14*l) * (28 + 28*(3*t+l+1)) ≤ ncols φ ∧
    ncols φ ≤ (10*t + 1 + 14*l) * (28 + 30*(3*t+l+1)) :=
  column_bounds (program φ)

theorem positive_width (φ : Formula t l) : 0 < ncols φ :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (size_bound φ).1

/-- Correctness, for every formula. Neither the extraction of a strip
from a stack nor the lifting of a solution assumes any registration,
external order tests or bound on the allowed folds. -/
theorem three_row_reduction (φ : Formula t l) :
    Satisfiable φ ↔ ∃ below, MapFolding.ValidStack (reduce φ) below :=
  (grid_reduction φ).trans (static_equivalence (program φ))

/-- Equivalently, use the repository's bounded-rank verifier. -/
theorem three_row_certificate (φ : Formula t l) :
    Satisfiable φ ↔ ∃ rank, MapFolding.check (reduce φ) rank = true :=
  (three_row_reduction φ).trans (MapFolding.exists_rank_iff_validStack _).symm

/-- An input in the single-word format. There are no comparison bits. -/
def output (φ : Formula t l) := Physical.serialize (reduce φ)

theorem explicit_size (φ : Formula t l) :
    (output φ).size = 5 * ncols φ - 3 ∧ ∀ b ∈ output φ, b = 0 ∨ b = 1 :=
  ⟨Physical.bit_count _, Physical.binary _⟩

theorem quadratic_bits (φ : Formula t l) :
    (output φ).size ≤ 6300 * (t+l+1)^2 := by
  let s := t+l+1
  have h₁ : 10*t + 1 + 14*l ≤ 14*s := by unfold s; omega
  have h₂ : 28 + 30*(3*t+l+1) ≤ 90*s := by unfold s; omega
  have bound : ncols φ ≤ (14*s)*(90*s) :=
    Nat.le_trans (size_bound φ).2 (Nat.mul_le_mul h₁ h₂)
  calc
    (output φ).size = 5 * ncols φ - 3 := (explicit_size φ).1
    _ ≤ 5 * ((14*s)*(90*s)) :=
      Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ bound)
    _ = 6300 * (t+l+1)^2 := by
      rw [Nat.pow_two]
      change 5 * ((14*s)*(90*s)) = (5*14*90)*(s*s)
      ac_rfl

theorem explicit_reduction (φ : Formula t l) :
    Satisfiable φ ↔ accepts (output φ) := by
  have width : ((output φ).size+3)/5 = ncols φ :=
    Physical.width_read (positive_width φ) (reduce φ)
  unfold accepts
  rw [width]
  constructor
  · intro h
    refine ⟨positive_width φ,(explicit_size φ).1,(explicit_size φ).2,?_⟩
    rw [output,Physical.round_trip]
    exact (three_row_reduction φ).mp h
  · rintro ⟨_,_,_,h⟩
    rw [output,Physical.round_trip] at h
    exact (three_row_reduction φ).mpr h

/-- Tests of the standalone word predicate, outside the image of the compiler. -/
theorem reject_malformed :
    ¬ accepts #[] ∧ ¬ accepts #[2,2] ∧ ¬ accepts #[0,0,0] := by
  refine ⟨?_,?_,?_⟩
  · intro h
    exact (Nat.lt_irrefl 0) h.1
  · intro h
    have a := h.2.2.1 2 (by decide)
    exact (show ¬ ((2 : Nat) = 0 ∨ 2 = 1) by decide) a
  · intro h
    exact (show ¬ ((3 : Nat) = 2) by decide) h.2.1

/-- Every order on the physical map transmits a feasible strip order
with prescribed parity at every row and column of every interior guard. -/
theorem seam_order {f : Transmission.Program} {o : Face f → Face f → Prop}
    (ok : MapFolding.ValidStack (assignment f) o) :
    ∃ r, Transmission.FeasibleReading f r ∧ Seams.Carries f o r :=
  Seams.from_order (fun {_} h => Frames.atlas h) ok

/-- The transmitted permutations are exactly the feasible ones. -/
theorem seam_image (f : Transmission.Program) (r : Rank) :
    Transmission.FeasibleReading f r ↔
      ∃ o, MapFolding.ValidStack (assignment f) o ∧ Seams.Carries f o r :=
  Seams.image (fun {_} h => Frames.atlas h) r

end ThreeRows
