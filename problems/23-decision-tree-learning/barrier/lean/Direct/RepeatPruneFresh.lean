import Direct.RepeatPruneCounts

/-!
# Suppressing repeated and determined tests

The pruning lemma starts from a fresh tree. Suppressing tests that
are already determined by the current assignment preserves the
function on that assignment and does not increase any occurrence count.
Thus a representation with a leaf and read budget can be used directly.
-/

open UniformBarrier
noncomputable section
namespace Direct.Repetition.Prune
open Cut

variable {I : Type} [DecidableEq I]

theorem occurs_prune (t : DT I) (F : Face I) (j : I) :
    occurs j (prune t F) ≤ occurs j t := by
  induction t generalizing F with
  | leaf => exact le_rfl
  | ask i l r il ir =>
    rw [prune]
    cases e : F i with
    | none => exact Nat.add_le_add_left (Nat.add_le_add (il _) (ir _)) _
    | some b =>
      cases b
      · exact ((il F).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
      · exact ((ir F).trans (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)

theorem fresh_representation (t : DT I) :
    ∃ u, Fresh u blank ∧ u.run = t.run ∧ u.leaves ≤ t.leaves ∧
      ∀ j, occurs j u ≤ occurs j t :=
  ⟨prune t blank,prune_fresh _ _,run_prune _ _,leaves_prune _ _,occurs_prune _ _⟩

variable [Fintype I] {s r D : ℕ} {τ : ℚ}

/-- No freshness hypothesis on the input tree is required for the true
witness. Even the separate occurrence count for each label is preserved
as an upper bound. -/
theorem popular_anytree (t : DT I) (size : t.leaves ≤ s) (cap : s ≤ 2^D)
    (read : ∀ i, occurs i t ≤ r) (rate : 0 ≤ τ) (m : ℕ) :
    ∃ o, Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧
      (∀ j, occurs j o ≤ occurs j t) ∧ Supported (Popular t.run τ m D) blank o ∧
      dist t.run o.run ≤ witnessBound s r m D τ := by
  obtain ⟨u,fr,eq,leaves,h⟩ := fresh_representation t
  have bound (i : I) := (h i).trans (read i)
  obtain ⟨o,tr,fo,dep,small,support,err⟩ :=
    popular_witness fr (leaves.trans size) cap bound rate m
  rw [eq] at support err
  exact ⟨o,fo,dep,small,fun j => (tr.occurs_le j).trans (h j),support,err⟩

end Direct.Repetition.Prune
