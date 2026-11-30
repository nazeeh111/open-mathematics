import Std.Tactic

namespace LOCC.CommonLine

abbrev Support := Fin 3 → Fin 3 → Bool

def width (f : Fin 3 → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat

def row (s : Support) (i : Fin 3) : Fin 3 → Bool := s i

def column (s : Support) (j : Fin 3) : Fin 3 → Bool := fun i => s i j

def overlap (f g : Fin 3 → Bool) : Nat := width fun i => f i && g i

def decode (a b c : Fin 8) : Support := fun i j =>
  Nat.testBit (if i = 0 then a.val else if i = 1 then b.val else c.val) j.val

private theorem exhaustive : ∀ a b c : Fin 8,
    let s := decode a b c
    (∀ i : Fin 3, 0 < width (row s i)) →
    (∀ j : Fin 3, 0 < width (column s j)) →
    (∀ i j : Fin 3, i ≠ j → overlap (row s i) (row s j) ≠ 1) →
    (∀ j k : Fin 3, j ≠ k → overlap (column s j) (column s k) ≠ 1) →
    (s 1 1 = false ∨ s 2 1 = false) →
    (s 1 2 = false ∨ s 2 2 = false) →
    width (column s 0) = 1 ∨ width (column s 1) = 1 ∨ width (column s 2) = 1 := by
  dsimp only
  decide

private def rowCode (r : Fin 3 → Bool) : Fin 8 :=
  ⟨(r 0).toNat + 2 * (r 1).toNat + 4 * (r 2).toNat, by
    cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> decide⟩

private theorem rowCode_spec (r : Fin 3 → Bool) :
    ∀ j : Fin 3, Nat.testBit (rowCode r).val j.val = r j := by
  intro j
  have position : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases position with h | h | h <;> subst j <;>
    cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;>
    simp [rowCode, h0, h1, h2] <;> decide

private theorem decode_rows (s : Support) :
    decode (rowCode (s 0)) (rowCode (s 1)) (rowCode (s 2)) = s := by
  funext i j
  have position : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases position with h | h | h <;> subst i <;>
    simpa [decode] using rowCode_spec _ j

/-- The two avoidance conditions force a singleton column in a unitary support.
    The nonempty and no-single-overlap tests are given for rows and columns. -/
theorem singleton_column (s : Support)
    (rows_nonempty : ∀ i : Fin 3, 0 < width (row s i))
    (columns_nonempty : ∀ j : Fin 3, 0 < width (column s j))
    (rows_orthogonal_support : ∀ i j : Fin 3, i ≠ j → overlap (row s i) (row s j) ≠ 1)
    (columns_orthogonal_support :
      ∀ j k : Fin 3, j ≠ k → overlap (column s j) (column s k) ≠ 1)
    (avoids_first : s 1 1 = false ∨ s 2 1 = false)
    (avoids_second : s 1 2 = false ∨ s 2 2 = false) :
    ∃ j : Fin 3, width (column s j) = 1 := by
  have h := exhaustive (rowCode (s 0)) (rowCode (s 1)) (rowCode (s 2))
  rw [decode_rows s] at h
  rcases h rows_nonempty columns_nonempty rows_orthogonal_support
    columns_orthogonal_support avoids_first avoids_second with h₀ | h₁ | h₂
  · exact ⟨0, h₀⟩
  · exact ⟨1, h₁⟩
  · exact ⟨2, h₂⟩

private theorem width_ne_one_of_sum_zero [Zero A] [Add A] [DecidableEq A]
    (zero_add : ∀ a : A, 0 + a = a) (add_zero : ∀ a : A, a + 0 = a)
    (f : Fin 3 → A) (sum_zero : f 0 + f 1 + f 2 = 0) :
    width (fun i => decide (f i ≠ 0)) ≠ 1 := by
  intro h
  by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;> by_cases h2 : f 2 = 0 <;>
    simp [width, h0, h1, h2] at h <;>
    simp_all

/-- Orthogonality precludes an overlap of size one over a scalar system
    in which conjugation preserves nonzero values and nonzero products
    cannot vanish. Each hypothesis states only the algebraic law used. -/
theorem overlap_ne_one_of_inner_zero [Zero A] [Add A] [Mul A] [DecidableEq A]
    (star : A → A) (star_zero : star 0 = 0)
    (star_nonzero : ∀ a, a ≠ 0 → star a ≠ 0)
    (zero_mul : ∀ a : A, 0 * a = 0) (mul_zero : ∀ a : A, a * 0 = 0)
    (nonzero_mul : ∀ a b : A, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (zero_add : ∀ a : A, 0 + a = a) (add_zero : ∀ a : A, a + 0 = a)
    (f g : Fin 3 → A)
    (inner_zero : star (f 0) * g 0 + star (f 1) * g 1 + star (f 2) * g 2 = 0) :
    overlap (fun i => decide (f i ≠ 0)) (fun i => decide (g i ≠ 0)) ≠ 1 := by
  have support_mul : (fun i : Fin 3 => decide (star (f i) * g i ≠ 0)) =
      fun i => decide (f i ≠ 0) && decide (g i ≠ 0) := by
    funext i
    by_cases hf : f i = 0
    · simp [hf, star_zero, zero_mul]
    · by_cases hg : g i = 0
      · simp [hg, mul_zero]
      · simp [hf, hg, nonzero_mul _ _ (star_nonzero _ hf) hg]
  have h := width_ne_one_of_sum_zero zero_add add_zero (fun i => star (f i) * g i)
    inner_zero
  rw [support_mul] at h
  exact h

theorem endpoint_difference (p q : Int) : (p + q)^2 - (p - q)^2 = 4 * (p * q) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_eq_add_neg, Int.add_mul,
    Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm q p]
  omega

end LOCC.CommonLine
