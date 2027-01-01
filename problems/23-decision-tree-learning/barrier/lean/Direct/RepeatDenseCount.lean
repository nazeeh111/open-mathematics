import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting tuples by their union of supports

A tuple with small union must include a draw adding few names to the
previous union. Read the tuple from right to left, so that its tail is
the previous history. Count the possible final draws separately for each
history. The sets of names used for the counts can be different.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Repetition.Dense

variable {A I : Type} {t : ℕ} [DecidableEq I]

/-- Union of the supports in an ordered tuple. -/
def names (supp : A → Finset I) (q : Fin t → A) : Finset I :=
  univ.biUnion fun i => supp (q i)

theorem names_cons (supp : A → Finset I) (q : Fin t → A) (f : A) :
    names supp (Fin.cons f q) = supp f ∪ names supp q := by
  ext j
  simp only [names, mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- The strict inequality forces a draw with at most R new names. -/
def small (supp : A → Finset I) (b R : ℕ) (q : Fin t → A) : Prop :=
  (names supp q).card ≤ b ∧ (names supp q).card < t * (R + 1)

variable [Fintype A]

/-- The local family near one fixed set of names. -/
def near (supp : A → Finset I) (R : ℕ) (B : Finset I) : Finset A :=
  univ.filter fun f => (supp f \ B).card ≤ R

theorem count_cons (p : (Fin (t + 1) → A) → Prop) :
    (univ.filter p).card =
      ∑ q : Fin t → A, (univ.filter fun f : A => p (Fin.cons f q)).card := by
  simp only [card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => A)).sum_comp
    (fun q => if p q then (1 : ℕ) else 0), Fintype.sum_prod_type, sum_comm]
  rfl

/-- If the tail was not yet small, every successful extension must
belong to the local family for the names in the tail. -/
theorem extension_count (supp : A → Finset I) {b R M : ℕ}
    (cap : ∀ B : Finset I, B.card ≤ b → (near supp R B).card ≤ M) (q : Fin t → A) :
    (univ.filter fun f : A => small supp b R (Fin.cons f q)).card ≤
      M + if small supp b R q then Fintype.card A else 0 := by
  by_cases h : small supp b R q
  · rw [if_pos h]
    exact (card_le_univ _).trans (Nat.le_add_left _ _)
  rw [if_neg h, add_zero]
  have size (f : A) (hf : small supp b R (Fin.cons f q)) : (names supp q).card ≤ b := by
    have u := hf.1
    rw [names_cons] at u
    exact (card_le_card subset_union_right).trans u
  by_cases hq : (names supp q).card ≤ b
  · refine le_trans (card_le_card ?_) (cap _ hq)
    intro f hf
    have lt := (mem_filter.mp hf).2.2
    rw [names_cons, ← card_sdiff_add_card, Nat.succ_mul] at lt
    have ge : t * (R + 1) ≤ (names supp q).card :=
      le_of_not_gt fun hlt => h ⟨hq, hlt⟩
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have empty : (univ.filter fun f : A => small supp b R (Fin.cons f q)) = ∅ := by
    ext f
    exact iff_of_false (fun hf => hq (size f (mem_filter.mp hf).2)) (by simp)
  rw [empty, card_empty]
  exact Nat.zero_le _

/-- Union bound with denominators cleared. The fraction of small
tuples is at most t times the maximum local fraction. -/
theorem small_union_count (supp : A → Finset I) {b R M : ℕ}
    (cap : ∀ B : Finset I, B.card ≤ b → (near supp R B).card ≤ M) (t : ℕ) :
    (univ.filter (small (t := t) supp b R)).card * Fintype.card A ≤
      t * M * Fintype.card A ^ t := by
  induction t with
  | zero =>
    have empty : univ.filter (small (t := 0) supp b R) = ∅ := by
      ext q
      simp [small]
    rw [empty]
    simp
  | succ t ih =>
    rw [count_cons]
    calc
      _ ≤ (∑ q : Fin t → A, (M + if small supp b R q then Fintype.card A else 0)) *
          Fintype.card A :=
        Nat.mul_le_mul_right _ (sum_le_sum fun q _ => extension_count supp cap q)
      _ = (Fintype.card A ^ t * M +
          (univ.filter (small (t := t) supp b R)).card * Fintype.card A) * Fintype.card A := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
          Fintype.card_fin, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
      _ ≤ (Fintype.card A ^ t * M + t * M * Fintype.card A ^ t) * Fintype.card A :=
        Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl ih)
      _ = _ := by rw [pow_succ]; ring

/-- A lower bound on the count of small tuples gives a single set B
accounting for a large fraction of all family members. -/
theorem extract_family [Nonempty A] [Fintype I] (supp : A → Finset I) {b R F : ℕ}
    (many : Fintype.card A ^ t ≤ (univ.filter (small (t := t) supp b R)).card * F) :
    ∃ B : Finset I, B.card ≤ b ∧ Fintype.card A ≤ t * F * (near supp R B).card := by
  let choices := univ.filter fun B : Finset I => B.card ≤ b
  have nonempty : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨B, hB, best⟩ := choices.exists_max_image (fun S => (near supp R S).card) nonempty
  refine ⟨B, (mem_filter.mp hB).2, ?_⟩
  have bound := small_union_count supp (b := b) (R := R)
    (fun S hS => best S (mem_filter.mpr ⟨mem_univ _, hS⟩)) t
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Fintype.card_pos (α := A)) (n := t))
  calc
    _ ≤ Fintype.card A * ((univ.filter (small (t := t) supp b R)).card * F) :=
      Nat.mul_le_mul_left _ many
    _ = (univ.filter (small (t := t) supp b R)).card * Fintype.card A * F := by ac_rfl
    _ ≤ (t * (near supp R B).card * Fintype.card A ^ t) * F := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

end Direct.Repetition.Dense
