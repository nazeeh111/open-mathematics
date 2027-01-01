import Direct.RepeatPivotCells

/-!
# Resampling at one prefix of a deterministic sample

We sum the discrepancy over the 2^d replacements of the d path bits.
For each replacement only the remaining bits are used in the two tree
evaluations. No accuracy bound is imposed on the chosen witnesses.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    {Q : J → Input I} {e m : ℕ} {E : Finset (Input I)} {S : Finset I} {a : Input I}

/-- The discrepancy need only hold for the events obtained by fixing a
single replacement pattern, independently of all guard choices. -/
theorem sample_guarded (C : Finset J)
    (h : ∀ j ∈ C, Agrees S (Q j) a ∧ Guarded S m E (Q j))
    (close : ∀ p : S → Bool, Close Q e (slice S a E p)) :
    C.card * 2^m * Fintype.card (Input I) ≤
      E.card * Fintype.card J + 2^S.card * e := by
  calc
    _ ≤ (∑ p : S → Bool, hits Q (slice S a E p)) * Fintype.card (Input I) :=
      Nat.mul_le_mul_right _ (incidences Q C h)
    _ ≤ ∑ p : S → Bool, ((slice S a E p).card * Fintype.card J + e) := by
      rw [sum_mul]
      exact sum_le_sum fun p _ => (close p).1
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_slices]
      simp [Fintype.card_fun]

/-- Any chosen subfamily of sample indices at the prefix having witnesses.
In probability units the estimate is 2^m Q(C) ≤ I_i + 2^d s² δ. -/
theorem sample_pivotal (acc : Accurate Q e) (t : UniformBarrier.Tree I) (i : I) (C : Finset J)
    (h : ∀ j ∈ C, Agrees S (Q j) a ∧ Witness t.run i S m (Q j)) :
    C.card * 2^m * Fintype.card (Input I) ≤
      (pivots t.run i).card * Fintype.card J + 2^S.card * (t.leaves^2*e) :=
  sample_guarded C (fun j hj => ⟨(h j hj).1,(h j hj).2.guarded⟩) (acc.slice t i S a)

/-- Exceptional indices are charged only at the prefix they reach. -/
def charge (Q : J → Input I) (B : Finset J) (S : Finset I) (a : Input I) : Finset J :=
  B.filter fun j => Agrees S (Q j) a

/-- True pivotal count at a prefix. Outside B, every pivotal sample at the
prefix must supply a witness. The proof uses discrepancy in both directions. -/
theorem prefix_pivotal (acc : Accurate Q e) (t : UniformBarrier.Tree I) (i : I) (B : Finset J)
    (supply : ∀ j, Q j ∈ face S a ∩ pivots t.run i → j ∉ B → Witness t.run i S m (Q j)) :
    (face S a ∩ pivots t.run i).card * Fintype.card J * 2^m ≤
      (pivots t.run i).card * Fintype.card J + 2^S.card * (t.leaves^2*e) +
      ((charge Q B S a).card * Fintype.card (Input I) + t.leaves^2*e) * 2^m := by
  let A := face S a ∩ pivots t.run i
  let rows := univ.filter fun j => Q j ∈ A
  let C := rows \ B
  have path (j : J) (hj : j ∈ rows) : Agrees S (Q j) a :=
    (mem_filter.mp (mem_inter.mp (mem_filter.mp hj).2).1).2
  have split : hits Q A ≤ C.card + (charge Q B S a).card := by
    refine (card_le_card (show rows ⊆ C ∪ charge Q B S a from ?_)).trans
      (card_union_le _ _)
    intro j hj
    by_cases bad : j ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨bad,path j hj⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,bad⟩)
  have good : ∀ j ∈ C, Agrees S (Q j) a ∧ Witness t.run i S m (Q j) := by
    intro j hj
    obtain ⟨hr,nb⟩ := mem_sdiff.mp hj
    exact ⟨path j hr,supply j (mem_filter.mp hr).2 nb⟩
  have start := (acc.reached t i S a).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ split) _)
  calc
    _ ≤ ((C.card + (charge Q B S a).card) * Fintype.card (Input I) +
          t.leaves^2*e) * 2^m := Nat.mul_le_mul_right _ start
    _ = C.card * 2^m * Fintype.card (Input I) +
        ((charge Q B S a).card * Fintype.card (Input I) + t.leaves^2*e) * 2^m := by ring
    _ ≤ _ := Nat.add_le_add_right (sample_pivotal acc t i C good) _

end Direct.Repetition.Pivot
