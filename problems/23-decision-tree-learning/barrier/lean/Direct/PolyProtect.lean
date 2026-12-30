import Direct.PolyFlip
import Direct.PolyLiftDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi

/-! Fractional certificates for changes on arbitrary sets of bits. -/

open Finset Direct.PolyFlip
noncomputable section
namespace Direct.PolySign

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
variable {p : (I → Bool) → ℝ} {L : ℝ} {x : I → Bool}

def signs {J : Type} (p : J → (I → Bool) → ℝ) (x : I → Bool) : J → Prop :=
  fun j => 0 < p j x

def Protects {A : Type} (u : (I → Bool) → A) (x : I → Bool) (B : ℝ) : Prop :=
  ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ B ∧
    ∀ z, u z ≠ u x → 1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i

/-- Pay unit cost on the pins and use the weights on all remaining changes. -/
theorem restore_pins {A : Type} {u : (I → Bool) → A} {C : ℝ}
    {S : Finset I} (size : (S.card : ℝ) ≤ C) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (budget : (∑ i, w i) ≤ L)
    (localBound : ∀ z, (∀ i ∈ S, z i = x i) → u z ≠ u x →
      1 ≤ ∑ i ∈ univ.filter (fun i => z i ≠ x i), w i) :
    Protects u x (C + L) := by
  let v := fun i => (if i ∈ S then (1 : ℝ) else 0) + w i
  have dominates (i : I) : w i ≤ v i := by
    dsimp [v]
    split <;> linarith
  have pos (i : I) : 0 ≤ v i := (hw i).trans (dominates i)
  refine ⟨v, pos, ?_, ?_⟩
  · unfold v
    rw [sum_add_distrib]
    refine add_le_add (le_trans ?_ size) budget
    rw [← sum_filter]
    simp
  intro z changed
  by_cases heq : ∀ i ∈ S, z i = x i
  · exact (localBound z heq changed).trans (sum_le_sum fun i _ => dominates i)
  push_neg at heq
  obtain ⟨i, his, hne⟩ := heq
  have one : 1 ≤ v i := by
    simp [v, his, hw i]
  exact one.trans (single_le_sum (f := v) (fun j _ => pos j)
    (mem_filter.mpr ⟨mem_univ i, hne⟩))

omit [DecidableEq I] in
/-- A changed set can reverse several signs at once. -/
theorem combine_signs {J : Type} [Fintype J] {q : J → (I → Bool) → ℝ}
    (all : ∀ j, Protects (fun z => 0 < q j z) x L) :
    Protects (signs q) x (Fintype.card J * L) := by
  classical
  unfold Protects at all
  choose w hw cost hit using all
  refine ⟨fun i => ∑ j, w j i, fun i => sum_nonneg fun j _ => hw j i, ?_, ?_⟩
  · rw [sum_comm]
    exact (sum_le_sum (fun j _ => cost j)).trans_eq
      (by rw [sum_const, nsmul_eq_mul, card_univ])
  intro z changed
  obtain ⟨j, bad⟩ : ∃ j, (0 < q j z) ≠ (0 < q j x) := by
    by_contra! h
    exact changed (funext h)
  exact (hit j z bad).trans (sum_le_sum fun i _ =>
    single_le_sum (f := fun t => w t i) (fun t _ => hw t i) (mem_univ j))

end Direct.PolySign
