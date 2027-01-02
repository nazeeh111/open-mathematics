import Direct.SectionMaskReadings
import Direct.FitFieldExist

/-!
# A deterministic sample for all internal mask tests

The regular sample on a pair of complete words works for all trial
readings with the specified leaf bound. It can be chosen before the
target function, the hidden factorization and the masks. The size bound
uses the existing binary-field construction for subcube discrepancy.
-/

open Finset
open UniformBarrier (Input)
open Direct.Fit (Regular)
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block Projection height entries wrongColumn)

variable {A B H Y I X : Type} {r s n w T : ℕ}

/-- Old row coordinates and the chosen trial column are fixed before an
entry is read. The other two parts of the word are the varying inputs. -/
def trialEntries (t : UniformBarrier.Tree (A ⊕ H ⊕ Y ⊕ B)) (b : Fin r → Word B)
    (a : Word A) (h : Word H) (y : Word Y) (j : Fin r) : Bool :=
  t.run (Sum.elim a (Sum.elim h (Sum.elim y (b j))))

theorem columnTrees_trial {t : UniformBarrier.Tree (A ⊕ H ⊕ Y ⊕ B)}
    (leaves : t.leaves ≤ s) (b : Fin r → Word B) :
    ColumnTrees s (trialEntries t b) := by
  intro a j
  let p : Input (H ⊕ Y) → Input (A ⊕ H ⊕ Y ⊕ B) :=
    fun x => Sum.elim a (Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) (b j)))
  have wire : Wiring p := by
    rintro (i | i | i | i)
    · exact .inl ⟨a i, fun _ => rfl⟩
    · exact .inr ⟨.inl i, fun _ => rfl⟩
    · exact .inr ⟨.inr i, fun _ => rfl⟩
    · exact .inl ⟨b j i, fun _ => rfl⟩
  have read : Readable s t.run := ⟨t, leaves, fun _ => rfl⟩
  exact read.wire wire

/-- The precision pays for an upper bound on the number of tree readings
in one local witness. -/
def precision (r s n : ℕ) : ℚ :=
  (1 / (2 * (n : ℚ))) / ((s : ℚ) ^ (2 * (r + 1) * r * r))

theorem precision_pos (r : ℕ) (hs : 0 < s) (hn : 0 < n) : 0 < precision r s n := by
  unfold precision
  positivity

theorem precision_le {k : ℕ} (hk : k ≤ r) (hs : 0 < s) (hn : 0 < n) :
    (s : ℚ) ^ (2 * (k + 1) * k * r) * precision r s n ≤ 1 / (2 * (n : ℚ)) := by
  have base : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have cap : 2 * (k + 1) * k * r ≤ 2 * (r + 1) * r * r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)) hk)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base cap)
    (precision_pos r hs hn).le).trans_eq ?_
  rw [precision, mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.mpr hs : (0 : ℚ) < s) _).ne']

variable [Fintype H] [Fintype Y] [Fintype I]

/-- Regularity on two complete words gives all answers simultaneously for
the actual entries, including components and masks chosen adaptively. -/
theorem deterministic [Fintype X] {W : X → Input (Coordinates H Y)}
    {f g : I → Word H → Word Y → Fin r → Bool} {L : Word H → Block I r}
    {P : Word Y → Projection r} (reg : Regular W (precision r s n))
    (trees : ColumnTrees s f) (hs : 0 < s)
    (factor : ∀ h y, entries g h y = L h * P y) (hr : 0 < r)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w)
    (dense : Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card)
    (room : 2 * (2 * 2 ^ (2 * (w + T))) * (windowBound r w + 1) ≤ n)
    (few : 2 * n * (2 * ∑ j, (wrongColumn f g j).card) < Fintype.card (Word Y)) :
    AllCorrect L (entries f) n (fun x => unpack (W x)) := by
  letI : Nonempty X := reg.nonempty
  have pos : 0 < n := lt_of_lt_of_le (by positivity) room
  intro C cap D E
  have localBound := component_bound hr (Growth.height_le L) width rows C
  have budget := (Nat.mul_le_mul_left _ (Nat.succ_le_succ localBound)).trans room
  apply sampled_iff factor cap width dense budget few
  exact regular_window trees pos reg (precision_le (Growth.height_le L) hs pos) D E

/-- A sample of the displayed size works uniformly over all eligible
trial data on the given coordinates. The sample does not depend on the
function, coefficient rows, or good exterior words. -/
theorem exists_deterministic (H Y I : Type) [Fintype H] [Fintype Y] [Fintype I]
    (hr : 0 < r) (hs : 0 < s)
    (width : Fintype.card H ≤ w) (rows : Fintype.card I ≤ 2 ^ w)
    (room : 2 * (2 * 2 ^ (2 * (w + T))) * (windowBound r w + 1) ≤ n) :
    ∃ m : ℕ, 0 < m ∧
      (m : ℚ) ≤ (2 * max 1 ((Fintype.card (Coordinates H Y) : ℚ) / precision r s n)) ^ 2 ∧
      ∃ W : Fin m → Input (Coordinates H Y), Regular W (precision r s n) ∧
      ∀ (f g : I → Word H → Word Y → Fin r → Bool) (L : Word H → Block I r)
        (P : Word Y → Projection r),
      ColumnTrees s f → (∀ h y, entries g h y = L h * P y) →
      Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card →
      2 * n * (2 * ∑ j, (wrongColumn f g j).card) < Fintype.card (Word Y) →
      AllCorrect L (entries f) n (fun x => unpack (W x)) := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) room
  obtain ⟨m, positive, bound, W, reg⟩ :=
    Direct.Fit.exists_regular_sample (Coordinates H Y) (precision_pos r hs pos)
  refine ⟨m, positive, bound, W, reg, ?_⟩
  intro f g L P trees factor dense few
  exact deterministic reg trees hs factor hr width rows dense room few

end Direct.Section.Mask
