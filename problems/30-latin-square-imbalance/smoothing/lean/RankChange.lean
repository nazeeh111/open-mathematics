import Equality

/-!
Finite rank changes for the uniform distance construction.
Run labels refer to the remaining runs *after* splitting at the deletion.
The orientations on a single run alternate with the rank parity. Either
parity can come first, and the prescribed odd integer can be negative.
-/

namespace Balance.Smoothing
open Finset
noncomputable section

def step (pos : Bool) (k : ℤ) : ℤ := if pos then k else -k

lemma step_neg (pos : Bool) (k : ℤ) : step (!pos) k = -step pos k := by
  cases pos <;> simp [step]

lemma step_abs (pos : Bool) (k : ℤ) : |step pos k| = |k| := by
  cases pos <;> simp [step]

variable {n : ℕ}

/-- Each run has one signed odd gap. Alternation is stated on every
two positions of different parity in the same run. -/
structure Runs (n : ℕ) where
  label : Fin n → ℕ
  positive : Fin n → Bool
  gap : ℕ → ℤ
  gap_odd : ∀ b, gap b % 2 = 1
  alternate : ∀ i j, label i = label j → i.val % 2 ≠ j.val % 2 →
    positive j = !positive i

namespace Runs
variable (R : Runs n)

def jump (i : Fin n) := step (R.positive i) (R.gap (R.label i))

def fits (i j : Fin n) : Prop :=
  R.label i = R.label j ∧ (j.val : ℤ) = i.val + R.jump i

lemma opposite {i j : Fin n} (h : R.fits i j) :
    R.jump j = -R.jump i := by
  have hodd := R.gap_odd (R.label i)
  have hj := h.2
  have hpar : i.val % 2 ≠ j.val % 2 := by
    unfold jump step at hj
    split at hj <;> omega
  rw [jump, jump, R.alternate i j h.1 hpar, ← h.1, step_neg]

lemma back {i j : Fin n} (h : R.fits i j) : R.fits j i := by
  refine ⟨h.1.symm, ?_⟩
  rw [R.opposite h, h.2]
  ring

lemma unique {i j k : Fin n} (h : R.fits i j) (h' : R.fits i k) : j = k := by
  have := h.2.trans h'.2.symm
  exact Fin.ext (by omega)

open Classical in
def shift (i : Fin n) : Fin n :=
  if h : ∃ j, R.fits i j then h.choose else i

lemma shift_of_fits {i j : Fin n} (h : R.fits i j) : R.shift i = j := by
  have h' : ∃ j, R.fits i j := ⟨j,h⟩
  rw [shift, dif_pos h']
  exact R.unique h'.choose_spec h

lemma unchanged {i : Fin n} (h : ¬ ∃ j, R.fits i j) : R.shift i = i := by
  rw [shift, dif_neg h]

theorem involutive : Function.Involutive R.shift := by
  intro i
  by_cases h : ∃ j, R.fits i j
  · obtain ⟨j,h⟩ := h
    rw [R.shift_of_fits h, R.shift_of_fits (R.back h)]
  · rw [R.unchanged h, R.unchanged h]

def edit : Equiv.Perm (Fin n) where
  toFun := R.shift
  invFun := R.shift
  left_inv := R.involutive
  right_inv := R.involutive

theorem realized {i j : Fin n} (h : R.fits i j) :
    ((R.edit i).val : ℤ) - i.val = R.jump i := by
  change ((R.shift i).val : ℤ) - i.val = _
  rw [R.shift_of_fits h, h.2]
  ring

theorem movement (i : Fin n) :
    |((R.edit i).val : ℤ) - i.val| ≤ |R.gap (R.label i)| := by
  by_cases h : ∃ j, R.fits i j
  · obtain ⟨j,h⟩ := h
    rw [R.realized h, jump, step_abs]
  · change |((R.shift i).val : ℤ) - i.val| ≤ _
    rw [R.unchanged h, sub_self, abs_zero]
    exact abs_nonneg _

def modified (P : Layout n) : Layout n where
  pos i := (P.pos i).trans R.edit
  col s := R.edit.bijective.comp (P.col s)

theorem latin (P : Layout n) : IsLatin (R.modified P).square :=
  (R.modified P).latin

theorem applied (P : Layout n) (i s : Fin n) :
    (layoutOf (R.latin P)).pos i s = R.edit (P.pos i s) :=
  (R.modified P).recover i s

theorem changed_distance (P : Layout n) (i j : Fin n) :
    (layoutOf (R.latin P)).D i j =
    ∑ s, |((R.edit (P.pos i s)).val : ℤ) - (R.edit (P.pos j s)).val| := by
  unfold Layout.D
  simp_rw [R.applied]

end Runs
end
end Balance.Smoothing
