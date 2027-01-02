import Direct.SectionMaskOracle

/-!
# Executable mask comparisons over the rationals

Each short block and each window is tested for full row rank. Its Gram
matrix is square of order at most `k + 1`, independent of the total number
of rows in the oracle matrix. All decisions below use exact rational
arithmetic. The correctness proof relates the Boolean result to `test`,
which is specified using dimensions of row spans.
-/

open Finset Matrix
namespace Direct.Section.Mask

open Growth (Word writeBits readBits)

variable {V I J C X : Type} [Fintype J] {k : ℕ}

private theorem dot_vanish {v : J → ℚ} (h : dotProduct v v = 0) : v = 0 := by
  have zero := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_self_nonneg (v i))).mp h
  exact funext fun i => mul_self_eq_zero.mp (zero i (mem_univ i))

/-- Expand along the first row of these small matrices. -/
private def determinant : {j : ℕ} → Matrix (Fin j) (Fin j) ℚ → ℚ
  | 0, _ => 1
  | j + 1, M => ∑ i : Fin (j + 1), (-1) ^ i.val * M 0 i *
      determinant (M.submatrix Fin.succ i.succAbove)

private theorem determinant_eq (M : Matrix (Fin k) (Fin k) ℚ) : determinant M = M.det := by
  induction k with
  | zero => rw [determinant, Matrix.det_isEmpty]
  | succ k ih =>
    rw [determinant, Matrix.det_succ_row_zero]
    exact sum_congr rfl fun i _ => by rw [ih]

/-- Exact full-row-rank test for a short matrix. -/
def fullRows (A : Matrix (Fin k) J ℚ) : Bool :=
  decide (determinant (A * Aᵀ) ≠ 0)

theorem fullRows_iff (A : Matrix (Fin k) J ℚ) : fullRows A = true ↔ rowRank A = k := by
  have rank : rowRank A = k ↔ Function.Injective A.vecMul := by
    rw [Matrix.vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin]
    exact eq_comm
  rw [fullRows, decide_eq_true_eq, determinant_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.vecMul_injective_iff_isUnit, rank]
  constructor
  · intro inj x y eq
    apply inj
    dsimp only at eq ⊢
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, eq]
  · intro inj
    change Function.Injective (A * Aᵀ).vecMulLinear
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change x ᵥ* (A * Aᵀ) = 0 at hx
    have h : dotProduct (x ᵥ* A) (x ᵥ* A) = 0 := by
      calc
        _ = dotProduct (x ᵥ* A) (Aᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct ((x ᵥ* A) ᵥ* Aᵀ) x := Matrix.dotProduct_mulVec _ _ _
        _ = 0 := by rw [Matrix.vecMul_vecMul, hx, zero_dotProduct]
    exact inj ((dot_vanish h).trans (Matrix.zero_vecMul A).symm)

/-- The last stage keeps every block. Other stages keep only full tuples. -/
def shortGate (A : Matrix (Fin k) J ℚ) : Matrix (Fin k) J ℚ :=
  if k = Fintype.card J ∨ fullRows A = true then A else 0

theorem shortGate_eq (A : Matrix (Fin k) J ℚ) : shortGate A = gate k A := by
  have bound : rowRank A ≤ k := (finrank_range_le_card A.row).trans_eq (Fintype.card_fin k)
  have criterion : k ≤ rowRank A ↔ rowRank A = k := bound.le_iff_eq.trans eq_comm
  simp only [shortGate, gate, fullRows_iff, criterion]

/-- Store the result of each rank test before the Gram product reuses
the selected rows. -/
private def selected (L : C → Matrix I J ℚ) (a : Witness k C I) :
    Matrix (Fin (k+1)) J ℚ :=
  let live := Array.ofFn fun i =>
    decide (k = Fintype.card J ∨ fullRows ((L (a i).1.1).submatrix (a i).1.2 id) = true)
  Matrix.of fun i =>
    if live[i.val]'(by simp [live]) then L (a i).1.1 ((a i).1.2 (a i).2) else 0

private theorem selected_eq (L : C → Matrix I J ℚ) (a : Witness k C I) (i : Fin (k+1)) :
    selected L a i = shortGate ((L (a i).1.1).submatrix (a i).1.2 id) (a i).2 := by
  funext j
  simp [selected, shortGate]
  split <;> rfl

/-- Only the selected row functions enter the computation. -/
def shortWindow (L M : C → Matrix I J ℚ) (a : Witness k C I) :
    Matrix (Fin (k + 1)) (J ⊕ J) ℚ :=
  let left := selected L a
  let right := selected M a
  Matrix.of fun i => Sum.elim (left i) (right i)

theorem shortWindow_eq (L M : C → Matrix I J ℚ) (a : Witness k C I) :
    shortWindow L M a = window k L M a := by
  apply Matrix.ext
  intro i j
  simp only [shortWindow, Matrix.of_apply, selected_eq, shortGate_eq]
  rfl

variable [DecidableEq V]

/-- Write one assignment using decidable membership of the component. -/
private def fill (C : Finset V) (c : Word C) (x : Word V) : Word V :=
  fun i => if hi : i ∈ C then c ⟨i, hi⟩ else x i

private theorem fill_eq (C : Finset V) (c : Word C) (x : Word V) :
    fill C c x = writeBits C c x := by
  funext i
  by_cases hi : i ∈ C <;> simp [fill, writeBits, hi]

private def second (D : Finset V) (x y : Word V) : Word V :=
  fun i => if i ∈ D then y i else x i

private theorem second_eq (D : Finset V) (x y : Word V) :
    second D x y = overwrite D x y := by
  funext i
  by_cases hi : i ∈ D <;> simp [second, overwrite, writeBits, readBits, hi]

variable [Fintype I] [Fintype X]

/-- Enumerate the local witnesses and accept if one reaches frequency `1/n`.
The oracle can compute each entry lazily from a membership query. -/
def runTest (k n : ℕ) (f : Word V → Matrix I J ℚ) (C D : Finset V)
    (draw : X → Word V × Word V) : Bool :=
  decide (∃ a : Witness k (Word C) I, Fintype.card X ≤ n * (univ.filter fun x =>
    fullRows (shortWindow
      (fun c => f (fill C c (draw x).1))
      (fun c => f (fill C c (second D (draw x).1 (draw x).2))) a) = true).card)

theorem runTest_iff (k n : ℕ) (f : Word V → Matrix I J ℚ) (C D : Finset V)
    (draw : X → Word V × Word V) :
    runTest k n f C D draw = true ↔ test k n f C D draw := by
  rw [runTest, decide_eq_true_eq, test]
  apply exists_congr
  intro a
  simp only [fullRows_iff, shortWindow_eq, fill_eq, second_eq]

end Direct.Section.Mask
