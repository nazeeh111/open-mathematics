import Direct.RepeatPruneCounts

/-!
# Descriptions along the original paths

Only the child taken on a nonexceptional input needs a description.
If a split is unavailable, the entire missing half of its face is
exceptional. The cheaper of two constant predictions costs at most
that much. The two answers may have different description lengths.
-/

open Finset UniformBarrier
namespace Direct.Section.Fit
open Repetition.Cut Repetition.Prune

variable {I : Type} [DecidableEq I] {U : Finset (Face I)} {E : Finset (Input I)}
    {F : Face I} {i : I} {l r : DT I} {d : ℕ}

/-- Before depth `d` every answer taken outside `E` leads to a face in `U`.
The address, face and question all refer to the comparison tree `t`. -/
def Covers (U : Finset (Face I)) (E : Finset (Input I)) (F : Face I)
    (t : DT I) (d : ℕ) : Prop :=
  ∀ p G j, Vertex F t p G j → p.length < d →
    ∀ x, x ∉ E → Fits G x → pin G j (x j) ∈ U

theorem Covers.left (h : Covers U E F (.ask i l r) (d+1)) :
    Covers U E (pin F i false) l d :=
  fun _ _ _ v lt => h _ _ _ (.left v) (Nat.succ_lt_succ lt)

theorem Covers.right (h : Covers U E F (.ask i l r) (d+1)) :
    Covers U E (pin F i true) r d :=
  fun _ _ _ v lt => h _ _ _ (.right v) (Nat.succ_lt_succ lt)

noncomputable section
variable [Fintype I]

/-- Fraction of words on `F` belonging to `E`. -/
def missed (E : Finset (Input I)) (F : Face I) : ℚ :=
  avg fun x => if write F x ∈ E then 1 else 0

theorem missed_blank (E : Finset (Input I)) :
    missed E blank = (E.card : ℚ) / Fintype.card (Input I) := by
  simp [missed, avg, write_blank, sum_boole]

theorem missed_nonneg (E : Finset (Input I)) (F : Face I) : 0 ≤ missed E F := by
  rw [← avg_const (I := I) 0]
  apply avg_mono
  intro x
  split <;> norm_num

theorem missed_split (E : Finset (Input I)) (a : F i = none) :
    missed E F = (missed E (pin F i false) + missed E (pin F i true)) / 2 := by
  let m (x : Input I) : ℚ := if x ∈ E then 1 else 0
  simpa only [ite_self] using conditional_split a m m

theorem Covers.blocked (h : Covers U E F (.ask i l r) (d+1))
    (a : F i = none) (b : Bool) (absent : pin F i b ∉ U) :
    1 / 2 ≤ missed E F := by
  have all (x : Input I) : write (pin F i b) x ∈ E := by
    obtain ⟨fits, bit⟩ := (fits_pin a).mp (write_fits (pin F i b) x)
    by_contra bad
    have hit := h [] F i .root (Nat.succ_pos _) _ bad fits
    rw [bit] at hit
    exact absent hit
  have one : missed E (pin F i b) = 1 := by simp [missed, all, avg_const]
  rw [missed_split E a]
  apply div_le_div_of_nonneg_right _ zero_le_two
  cases b
  · rw [one]
    exact le_add_of_nonneg_right (missed_nonneg _ _)
  · rw [one]
    exact le_add_of_nonneg_left (missed_nonneg _ _)

/-- The first term pays for missing answers. The second pays half
the probability of still needing a test at the depth limit. -/
def allowance (E : Finset (Input I)) (F : Face I)
    (t : DT I) (d : ℕ) : ℚ := missed E F + unresolved t d / 2

end

omit [DecidableEq I] in
theorem unresolved_nonneg (t : DT I) (d : ℕ) : 0 ≤ unresolved t d := by
  induction t generalizing d with
  | leaf => exact le_rfl
  | ask i l r il ir =>
    cases d with
    | zero => exact zero_le_one
    | succ d => exact div_nonneg (add_nonneg (il d) (ir d)) zero_le_two

omit [DecidableEq I] in
/-- An unresolved subtree uses at least two leaves. -/
theorem unresolved_twice (t : DT I) (d : ℕ) :
    2 * unresolved t d ≤ (t.leaves : ℚ) / 2^d := by
  induction t generalizing d with
  | leaf =>
    rw [unresolved, mul_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  | ask i l r il ir =>
    cases d with
    | zero =>
      rw [unresolved, mul_one, pow_zero, div_one, Tree.leaves]
      have pos (u : DT I) : 1 ≤ u.leaves := by
        induction u with
        | leaf => exact le_rfl
        | ask _ _ _ a _ => exact a.trans (Nat.le_add_right _ _)
      exact_mod_cast Nat.add_le_add (pos l) (pos r)
    | succ d =>
      rw [unresolved, Tree.leaves, Nat.cast_add, pow_succ, ← div_div,
        add_div (l.leaves : ℚ) (r.leaves : ℚ), ← mul_div_assoc, mul_add]
      exact div_le_div_of_nonneg_right (add_le_add (il d) (ir d)) zero_le_two

variable [Fintype I]

theorem allowance_split (E : Finset (Input I)) (a : F i = none)
    (l r : DT I) (d : ℕ) :
    allowance E F (.ask i l r) (d+1) =
      (allowance E (pin F i false) l d + allowance E (pin F i true) r d) / 2 := by
  rw [allowance, allowance, allowance, missed_split E a, unresolved]
  ring

theorem allowance_bound {t : DT I} {s : ℕ} {δ : ℚ} (size : t.leaves ≤ s)
    (small : (E.card : ℚ) / Fintype.card (Input I) ≤ δ) (d : ℕ) :
    allowance E blank t d ≤ δ + (s : ℚ) / 2^d / 4 := by
  rw [allowance, missed_blank]
  apply add_le_add small
  have le := (unresolved_twice t d).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (pow_nonneg zero_le_two _))
  linarith only [le]

end Direct.Section.Fit
