import Direct.TollPrivate

/-! A mixed difference at a maximal support point forces one cube to cover the missing positions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X R I : Type} [DecidableEq X] [Ring R]
    {A Y H Z U M : Finset X} {i : X} {w : R} {f : Finset X → R}

def term (H Z : Finset X) (w : R) (x : Finset X) : R :=
  if H ⊆ x ∧ Disjoint Z x then w else 0

def diff (M Y : Finset X) (f : Finset X → R) : R :=
  ∑ B ∈ M.powerset, (-1 : R)^B.card * f (Y ∪ B)

theorem diff_maximal (live : f Y ≠ 0)
    (peak : ∀ Z, Y ⊆ Z → Z ⊆ U → f Z ≠ 0 → Z ⊆ Y)
    (small : Y ⊆ U) :
    diff (U \ Y) Y f ≠ 0 := by
  unfold diff
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simpa using live
  intro B hB n
  have sub := mem_powerset.mp hB
  have gone : f (Y ∪ B) = 0 := by
    by_contra p
    have q := peak _ subset_union_left (union_subset small (sub.trans sdiff_subset)) p
    obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr n
    exact (mem_sdiff.mp (sub hb)).2 (q (mem_union_right _ hb))
  rw [gone, mul_zero]

theorem free_pin (a : i ∉ H) (b : i ∉ Z) (A : Finset X) :
    term H Z w (insert i A) = term H Z w A := by
  have e : (H ⊆ insert i A) ↔ (H ⊆ A) := by
    refine ⟨fun h j hj => ?_, fun h => h.trans (subset_insert ..)⟩
    rcases mem_insert.mp (h hj) with rfl|p
    · exact False.elim (a hj)
    · exact p
  simp only [term, e, disjoint_insert_right, b, not_false_eq_true, true_and]

theorem miss_zero (p : i ∈ M) (q : i ∉ H ∪ Z) :
    diff M Y (term H Z w) = 0 := by
  obtain ⟨m,hm,h⟩ : ∃ m, i ∉ m ∧ M = insert i m :=
    ⟨M.erase i, by simp, (insert_erase p).symm⟩
  have a : i ∉ H := fun b => q (mem_union_left _ b)
  have b : i ∉ Z := fun c => q (mem_union_right _ c)
  rw [h, diff, sum_powerset_insert hm, ← sum_add_distrib]
  apply sum_eq_zero
  intro B hB
  have n : i ∉ B := fun c => hm (mem_powerset.mp hB c)
  rw [card_insert_of_not_mem n, show Y ∪ insert i B = insert i (Y ∪ B) by ext; simp, free_pin a b, pow_succ,
      mul_neg_one, neg_mul, add_neg_cancel]

theorem pins_cover (d : diff M Y (term H Z w) ≠ 0) :
    M ⊆ H ∪ Z := by
  intro i hi
  exact by_contra (fun q => d (miss_zero hi q))

theorem survives (d : diff (U \ Y) Y (term H Z w) ≠ 0) (h : Y ⊆ U) :
    H ⊆ U ∧ Disjoint Z Y := by
  by_contra bad
  apply d
  apply sum_eq_zero
  intro B hB
  have sub := mem_powerset.mp hB
  have no : ¬(H ⊆ Y ∪ B ∧ Disjoint Z (Y ∪ B)) :=
    fun p => bad ⟨p.1.trans (union_subset h (sub.trans sdiff_subset)),
      Disjoint.mono_right subset_union_left p.2⟩
  rw [term, if_neg no, mul_zero]

theorem diff_member {J : Finset I} {g : I → Finset X → R}
    (d : diff M Y (fun x => ∑ j ∈ J, g j x) ≠ 0) :
    ∃ j ∈ J, diff M Y (g j) ≠ 0 := by
  by_contra! bad
  apply d
  unfold diff
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero bad

theorem recover_mask (h : Y ⊆ U) (d : diff (U \ Y) Y (term H Z w) ≠ 0) :
    H ⊆ U ∧ U \ Y ⊆ H ∪ Z ∧ ∃ B ∈ H.powerset, U \ (Z ∪ B) = Y := by
  obtain ⟨small,dis⟩ := survives d h
  have cov := pins_cover d
  refine ⟨small, cov, H \ Y, mem_powerset.mpr sdiff_subset, ?_⟩
  ext i
  constructor
  · intro p
    obtain ⟨a,b⟩ := mem_sdiff.mp p
    by_contra n
    rcases mem_union.mp (cov (mem_sdiff.mpr ⟨a,n⟩)) with hi|hi
    · exact b (mem_union_right _ (mem_sdiff.mpr ⟨hi,n⟩))
    · exact b (mem_union_left _ hi)
  · intro p
    refine mem_sdiff.mpr ⟨h p, ?_⟩
    intro q
    rcases mem_union.mp q with hi|hi
    · exact disjoint_left.mp dis hi p
    · exact (mem_sdiff.mp hi).2 p

end Direct.Slice
