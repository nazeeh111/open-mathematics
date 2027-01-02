import Direct.SectionMask
import Mathlib.Data.Fintype.Pi

/-!
# Local witnesses for a rank test

Computing a threshold on an entire tall block can involve all its entries.
For a test with bounded access, form one block for every ordered selection
of `k` rows, and apply the threshold separately to these short blocks.
The no-growth rank cap and invariance on invisible coordinates both pass
to this test. The comparison has a witness inspecting at most `k + 1`
short blocks on each side. Conversely, fixing one row selection throughout
a comparison gives a submatrix, as needed for the common transfer.
-/

noncomputable section
namespace Direct.Section.Mask

open Module

variable {C I J K : Type}

/-- Selecting rows permits repetitions, so every ordered tuple is allowed. -/
def pick (A : Matrix I J ℚ) (d : K → I) : Matrix K J ℚ := A.submatrix d id

theorem rows_pick_le (A : Matrix I J ℚ) (d : K → I) : rows (pick A d) ≤ rows A :=
  rows_le fun i => row_mem A (d i)

/-- Regard each ordered tuple as an additional block index. -/
def tuples (k : ℕ) (L : C → Matrix I J ℚ) :
    C × (Fin k → I) → Matrix (Fin k) J ℚ :=
  fun cd => pick (L cd.1) cd.2

theorem rows_tuples_le (k : ℕ) (L : C → Matrix I J ℚ) :
    rows (stack (tuples k L)) ≤ rows (stack L) := by
  apply rows_le
  rintro ⟨⟨c, d⟩, i⟩
  exact row_mem (stack L) (c, d i)

variable [Fintype J]

theorem rowRank_pick_le (A : Matrix I J ℚ) (d : K → I) :
    rowRank (pick A d) ≤ rowRank A :=
  Submodule.finrank_mono (rows_pick_le A d)

theorem rowRank_tuples_le (k : ℕ) (L : C → Matrix I J ℚ) :
    rowRank (stack (tuples k L)) ≤ rowRank (stack L) :=
  Submodule.finrank_mono (rows_tuples_le k L)

/-- A rank lower bound has a witness consisting of that many independent
rows of the matrix itself. -/
theorem le_rowRank_iff (A : Matrix I J ℚ) (k : ℕ) :
    k ≤ rowRank A ↔ ∃ d : Fin k → I, rowRank (pick A d) = k := by
  constructor
  · intro h
    obtain ⟨B, a, _, span, ind⟩ := exists_linearIndependent' ℚ A.row
    letI : Finite B := ind.finite
    letI : Fintype B := Fintype.ofFinite B
    have bound : k ≤ Fintype.card B := by
      rw [← finrank_span_eq_card ind, span]
      exact h
    let e := (Fintype.equivFin B).symm
    have sub := ind.comp (e ∘ Fin.castLE bound)
      (e.injective.comp (Fin.castLE_injective bound))
    exact ⟨a ∘ e ∘ Fin.castLE bound, (finrank_span_eq_card sub).trans (Fintype.card_fin _)⟩
  · rintro ⟨d, hd⟩
    exact hd.ge.trans (rowRank_pick_le A d)

/-- A selected basis gives exactly the same row space after every exterior
map, whether or not that map is invertible. -/
theorem rows_pick_mul_eq {A : Matrix I J ℚ} {d : K → I}
    (full : rowRank A ≤ rowRank (pick A d)) (P : Matrix J J ℚ) :
    rows (pick A d * P) = rows (A * P) := by
  rw [rows_mul, rows_mul,
    Submodule.eq_of_le_of_finrank_le (rows_pick_le A d) full]

/-- An exterior change witnessed somewhere is seen on a selected basis. -/
theorem pick_change {A : Matrix I J ℚ} {d : K → I} {P Q : Matrix J J ℚ}
    (full : rowRank A ≤ rowRank (pick A d)) (diff : A * P ≠ A * Q) :
    pick A d * P ≠ pick A d * Q := by
  intro eq
  have onRows : Set.EqOn P.vecMulLinear Q.vecMulLinear (Set.range (pick A d).row) := by
    rintro _ ⟨i, rfl⟩
    exact congrArg (fun B : Matrix K J ℚ => B.row i) eq
  have same : rows (pick A d) = rows A :=
    Submodule.eq_of_le_of_finrank_le (rows_pick_le A d) full
  apply diff
  apply Matrix.ext
  intro i j
  have hm : A.row i ∈ rows (pick A d) := same.symm ▸ row_mem A i
  exact congrFun (LinearMap.eqOn_span onRows hm) j

@[simp] theorem gate_zero (k : ℕ) : gate k (0 : Matrix I J ℚ) = 0 := by
  simp [gate]

/-- A change from an eligible endpoint remains a change after thresholding. -/
theorem gate_change {A B : Matrix I J ℚ} {k : ℕ} (live : k = Fintype.card J ∨ k ≤ rowRank A)
    (diff : A ≠ B) : gate k A ≠ gate k B := by
  rw [gate, if_pos live, gate]
  split
  · exact diff
  · rename_i low
    intro eq
    apply low
    refine live.imp_right (fun high => high.trans ?_)
    rw [eq, rowRank]
    have bot : rows (0 : Matrix I J ℚ) = ⊥ :=
      le_bot_iff.mp (rows_le fun _ => Submodule.zero_mem _)
    rw [bot, finrank_bot]
    exact Nat.zero_le _

/-- Applying the tall-block threshold before the short-block threshold
does not affect the result. -/
theorem gate_pick_gate (k : ℕ) (A : Matrix I J ℚ) (d : K → I) :
    gate k (pick (gate k A) d) = gate k (pick A d) := by
  by_cases live : k = Fintype.card J ∨ k ≤ rowRank A
  · rw [show gate k A = A from if_pos live]
  have small : ¬(k = Fintype.card J ∨ k ≤ rowRank (pick A d)) :=
    fun h => live (h.imp_right (fun b => b.trans (rowRank_pick_le _ _)))
  rw [show gate k A = 0 from if_neg live, show pick (0 : Matrix I J ℚ) d = 0 from rfl,
    gate_zero, gate, if_neg small]

theorem filtered_tuples_congr {k : ℕ} {L M : C → Matrix I J ℚ}
    (he : filtered k L = filtered k M) :
    filtered k (tuples k L) = filtered k (tuples k M) := by
  have eq (c : C) : gate k (L c) = gate k (M c) :=
    Matrix.ext fun i j => congrArg (fun A => A (c, i) j) he
  apply Matrix.ext
  rintro ⟨⟨c, d⟩, i⟩ j
  change gate k (pick (L c) d) i j = gate k (pick (M c) d) i j
  rw [← gate_pick_gate, eq, gate_pick_gate]

/-- For each fixed row selection, the smaller comparison is obtained by
retaining the corresponding rows on both sides. -/
theorem fixed_pick_rank_le (k : ℕ) (L M : C → Matrix I J ℚ) (d : Fin k → I) :
    rowRank (pair (filtered k (fun c => pick (L c) d))
      (filtered k (fun c => pick (M c) d))) ≤
    rowRank (pair (filtered k (tuples k L)) (filtered k (tuples k M))) := by
  apply Submodule.finrank_mono
  apply rows_le
  rintro ⟨c, i⟩
  exact row_mem (pair (filtered k (tuples k L)) (filtered k (tuples k M))) ((c, d), i)

/-- At the final stage, repeating all ordered selections has exactly the same
effect on rank as using the original unthresholded comparison. -/
theorem tuples_final (L M : C → Matrix I J ℚ) (pos : 0 < Fintype.card J) :
    rowRank (pair (filtered (Fintype.card J) (tuples (Fintype.card J) L))
      (filtered (Fintype.card J) (tuples (Fintype.card J) M))) =
    rowRank (pair (stack L) (stack M)) := by
  rw [filtered_final, filtered_final, rowRank, rowRank]
  apply congrArg (fun S : Submodule ℚ ((J ⊕ J) → ℚ) => finrank ℚ S)
  apply le_antisymm
  · apply rows_le
    rintro ⟨⟨c, d⟩, i⟩
    exact row_mem (pair (stack L) (stack M)) (c, d i)
  · apply rows_le
    rintro ⟨c, i⟩
    exact row_mem (pair (stack (tuples (Fintype.card J) L))
      (stack (tuples (Fintype.card J) M))) ((c, fun _ => i), ⟨0, pos⟩)

/-- A proposed witness specifies the block, the ordered tuple and the
retained row from that tuple for each of the `k + 1` rows. -/
abbrev Witness (k : ℕ) (C I : Type) :=
  Fin (k + 1) → (C × (Fin k → I)) × Fin k

def window (k : ℕ) (L M : C → Matrix I J ℚ) (a : Witness k C I) :
    Matrix (Fin (k + 1)) (J ⊕ J) ℚ :=
  pick (pair (filtered k (tuples k L)) (filtered k (tuples k M))) a

theorem test_iff_window (k : ℕ) (L M : C → Matrix I J ℚ) :
    k < rowRank (pair (filtered k (tuples k L)) (filtered k (tuples k M))) ↔
      ∃ a : Witness k C I, rowRank (window k L M a) = k + 1 :=
  le_rowRank_iff _ (k + 1)

/-- Selection of the short rows commutes with each exterior multiplication. -/
theorem observed_iff_window (k : ℕ) (L M : C → Matrix I J ℚ) (P Q : Matrix J J ℚ) :
    k < rowRank (pair (observed k (tuples k L) P) (observed k (tuples k M) Q)) ↔
      ∃ a : Witness k C I, rowRank (window k (fun c => L c * P) (fun c => M c * Q) a) = k + 1 :=
  test_iff_window k (fun c => L c * P) (fun c => M c * Q)

/-- No values outside the two specified lists of `k (k + 1)` rows can change
the witness matrix, even if the input matrices violate the rank cap. -/
theorem window_congr {k : ℕ} {L M L' M' : C → Matrix I J ℚ} (a : Witness k C I)
    (hL : ∀ i t, (L (a i).1.1).row ((a i).1.2 t) = (L' (a i).1.1).row ((a i).1.2 t))
    (hM : ∀ i t, (M (a i).1.1).row ((a i).1.2 t) = (M' (a i).1.1).row ((a i).1.2 t)) :
    window k L M a = window k L' M' a := by
  have left (i) : tuples k L (a i).1 = tuples k L' (a i).1 :=
    Matrix.ext fun t j => congrFun (hL i t) j
  have right (i) : tuples k M (a i).1 = tuples k M' (a i).1 :=
    Matrix.ext fun t j => congrFun (hM i t) j
  apply Matrix.ext
  intro i j
  change Sum.elim (gate k (tuples k L (a i).1) (a i).2)
      (gate k (tuples k M (a i).1) (a i).2) j =
    Sum.elim (gate k (tuples k L' (a i).1) (a i).2)
      (gate k (tuples k M' (a i).1) (a i).2) j
  rw [left, right]

theorem witness_count [Fintype C] [Fintype I] (k : ℕ) :
    Fintype.card (Witness k C I) =
      (Fintype.card C * Fintype.card I ^ k * k) ^ (k + 1) := by
  simp only [Witness, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]

/-- An exponential bound in the width when the rank bound is fixed. -/
theorem witness_count_le [Fintype C] [Fintype I] {k r w : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (hc : Fintype.card C ≤ 2 ^ w) (hi : Fintype.card I ≤ 2 ^ w) :
    Fintype.card (Witness k C I) ≤ (r * 2 ^ ((r + 1) * w)) ^ (r + 1) := by
  have pow : Fintype.card I ^ k ≤ (2 ^ w) ^ r :=
    (Nat.pow_le_pow_left hi k).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk)
  have base : Fintype.card C * Fintype.card I ^ k * k ≤ r * 2 ^ ((r + 1) * w) := by
    rw [Nat.mul_comm (r + 1), pow_mul, pow_succ, Nat.mul_comm _ k, Nat.mul_comm ((2 ^ w) ^ r)]
    exact Nat.mul_le_mul hk (Nat.mul_le_mul hc pow)
  rw [witness_count]
  exact (Nat.pow_le_pow_left base _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos hr (Nat.pow_pos (by decide))) (Nat.succ_le_succ hk))

end Direct.Section.Mask
