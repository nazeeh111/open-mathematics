import Direct.SectionMaskErrors
import Direct.SectionGrowthErrors

/-!
# Mask answers on the Boolean cube

The exterior mask can change at every comparison. Splitting an exterior
word at that mask preserves both the full-rank count and the number of
erroneous readings. Consequently one set of bounds certifies every answer.
A negative answer followed by a positive answer after adding one position
certifies a new internal target position.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

open Growth (Word Block Projection height target writeBits)

variable {H I Y : Type} {r : ℕ}

/-- Exterior bits shared between the two draws. -/
abbrev Shared (E : Finset Y) := Word {i : Y // i ∉ E}

/-- The shared and fresh exterior bits form one uniform exterior word. -/
def merge (E : Finset Y) : Shared E × Word E ≃ Word Y :=
  (Equiv.prodComm _ _).trans
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bool)).symm

theorem merge_fresh {E : Finset Y} {i : Y} (hi : i ∈ E) (s : Shared E) (u : Word E) :
    merge E (s, u) i = u ⟨i, hi⟩ := by
  change (if h : i ∈ E then u ⟨i, h⟩ else s ⟨i, h⟩) = _
  exact dif_pos hi

theorem merge_shared {E : Finset Y} {i : Y} (hi : i ∉ E) (s : Shared E) (u : Word E) :
    merge E (s, u) i = s ⟨i, hi⟩ := by
  change (if h : i ∈ E then u ⟨i, h⟩ else s ⟨i, h⟩) = _
  exact dif_neg hi

variable [Fintype H] [Fintype Y]

theorem good_merge (P : Word Y → Projection r) (E : Finset Y) :
    (∑ s, (good (fun u => P (merge E (s, u)))).card) = (Growth.good P).card := by
  have eq := Fintype.sum_equiv (merge E)
    (fun p => if rowRank (P (merge E p)) = r then 1 else (0 : ℕ))
    (fun y => if rowRank (P y) = r then 1 else (0 : ℕ)) (fun _ => rfl)
  simpa only [good, Growth.good, card_filter, Fintype.card_fin, Fintype.sum_prod_type] using eq

theorem errors_merge (L : Word H → Block I r) (P : Word Y → Projection r)
    (M : Word H → Word Y → Block I r) (E : Finset Y) :
    (univ.filter (fun z : Word H × Shared E × Word E =>
      M z.1 (merge E z.2) ≠ L z.1 * P (merge E z.2))).card =
    (Growth.pairs fun h y => M h y ≠ L h * P y).card := by
  rw [Growth.pairs, card_filter, card_filter]
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Word H)) (merge E))
  intro z
  by_cases eq : M z.1 (merge E z.2) = L z.1 * P (merge E z.2) <;> simp [eq]

/-- The rank test uses only the readings, a component, the masks on the
two parts of the word, the current rank and the reciprocal threshold. -/
def answer (k n : ℕ) (M : Word H → Word Y → Block I r)
    (C D : Finset H) (E : Finset Y) : Prop :=
  Fintype.card (Word H × Word H × Shared E × Word E × Word E) ≤
    n * (samples k (fun h s u => tuples k (fun c => M (writeBits C c h) (merge E (s, u))))
      (overwrite D)).card

variable {L : Word H → Block I r} {P : Word Y → Projection r}
    {M : Word H → Word Y → Block I r} {C : Finset H} {w T n : ℕ}
    (noGrowth : height (Growth.stack L C) ≤ height L)
    (width : Fintype.card H ≤ w)
    (dense : Fintype.card (Word Y) ≤ 2 ^ T * (Growth.good P).card)
    (small : 2 * 2 ^ (2 * (w + T)) ≤ n)
    (few : n * (2 * (Growth.pairs fun h y => M h y ≠ L h * P y).card) < Fintype.card (Word Y))

include noGrowth width dense small few

/-- Exactness holds simultaneously for every pair of masks. -/
theorem answer_iff (D : Finset H) (E : Finset Y) :
    answer (height L) n M C D E ↔
      Positive (height L) (shortBlocks L C) (overwrite (D ∩ target L)) := by
  apply short_mask_of_errors (M := fun h s u => M h (merge E (s, u)))
    (P := fun s u => P (merge E (s, u))) noGrowth width _ small _ D
  · rw [good_merge, Fintype.card_congr (merge E)]
    exact dense
  · change n * (2 * (univ.filter (fun z : Word H × Shared E × Word E =>
      M z.1 (merge E z.2) ≠ L z.1 * P (merge E z.2))).card) < _
    rw [errors_merge, Fintype.card_congr (merge E)]
    exact few

theorem answer_no {D : Finset H} (disj : D ∩ target L = ∅) (E : Finset Y) :
    ¬ answer (height L) n M C D E := by
  rw [answer_iff noGrowth width dense small few, disj, overwrite_empty]
  exact not_positive_self (short_cap noGrowth)

theorem answer_congr {D D' : Finset H} (eq : D ∩ target L = D' ∩ target L)
    (E E' : Finset Y) : answer (height L) n M C D E ↔ answer (height L) n M C D' E' := by
  rw [answer_iff noGrowth width dense small few, answer_iff noGrowth width dense small few, eq]

/-- A change from no to yes cannot come from the exterior, and an added
internal bit must be a new member of the target set. -/
theorem new_target {D : Finset H} {E E' : Finset Y} {i : H}
    (no : ¬ answer (height L) n M C D E)
    (yes : answer (height L) n M C (insert i D) E') :
    i ∈ target L ∧ i ∉ D := by
  have ne : D ∩ target L ≠ insert i D ∩ target L := fun eq =>
    no ((answer_congr noGrowth width dense small few eq E E').mpr yes)
  constructor
  · by_contra invisible
    apply ne
    ext j
    by_cases hj : j = i <;> simp [hj, invisible]
  · intro mem
    exact ne (by rw [insert_eq_of_mem mem])

end Direct.Section.Mask
