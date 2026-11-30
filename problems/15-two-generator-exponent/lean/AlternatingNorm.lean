import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace AlternatingNorm

abbrev F := ZMod 13

/-- Entry of the k-th power of the lower Jordan block with ones on the
diagonal and first subdiagonal. Rows and columns are numbered from zero. -/
def powerEntry (k r c : ℕ) : ℕ := if r < c then 0 else k.choose (r-c)

/-- Entry in the sum of the Jordan powers with indices 0,...,k-1. -/
def prefixEntry (k r c : ℕ) : ℕ := if r < c then 0 else k.choose (r-c+1)

theorem power_start (r c : ℕ) : powerEntry 0 r c = if r = c then 1 else 0 := by
  unfold powerEntry
  split <;> split <;> rename_i h e
  · omega
  · rfl
  · simp [e]
  · apply Nat.choose_eq_zero_of_lt
    omega

theorem power_top (k c : ℕ) : powerEntry (k+1) 0 c = powerEntry k 0 c := by
  cases c <;> simp [powerEntry]

/-- Left multiplication by the Jordan block adds the preceding row. -/
theorem power_step (k r c : ℕ) :
    powerEntry (k+1) (r+1) c = powerEntry k (r+1) c + powerEntry k r c := by
  by_cases h : r + 1 < c
  · simp [powerEntry, h, show r < c by omega]
  by_cases e : r + 1 = c
  · subst c; simp [powerEntry]
  have h' : ¬ r < c := by omega
  have sub : r+1-c = r-c+1 := by omega
  simp [powerEntry,h,h',sub,Nat.choose_succ_succ',Nat.add_comm]

theorem prefix_start (r c : ℕ) : prefixEntry 0 r c = 0 := by
  simp [prefixEntry]

theorem prefix_step (k r c : ℕ) :
    prefixEntry (k+1) r c = prefixEntry k r c + powerEntry k r c := by
  by_cases h : r < c <;> simp [prefixEntry,powerEntry,h,Nat.choose_succ_succ',Nat.add_comm]

private def block (sign : F) (k offset : ℕ) : Matrix (Fin 3) (Fin 3) F :=
  fun r c => sign * (prefixEntry k (r.val + offset) c.val : F)

/-- The first three columns are e₀,e₁,e₂. The last three are the first
three columns of the signed Jordan prefix sum. -/
def columns (sign : F) (k : ℕ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F :=
  Matrix.fromBlocks 1 (block sign k 0) 0 (block sign k 3)

private theorem det_columns (sign : F) (k : ℕ) :
    (columns sign k).det = (block sign k 3).det := by
  rw [columns, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

theorem positive_norm :
    (∑ k ∈ Finset.range 13, (columns 1 k).det) = 7 := by
  simp_rw [det_columns, Matrix.det_fin_three]
  decide

theorem negative_norm :
    (∑ k ∈ Finset.range 13, (columns (-1) k).det) = 6 := by
  simp_rw [det_columns, Matrix.det_fin_three]
  decide

#print axioms positive_norm
#print axioms negative_norm
end AlternatingNorm
