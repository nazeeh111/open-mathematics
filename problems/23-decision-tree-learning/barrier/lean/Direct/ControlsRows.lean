import Direct.ControlsPacking

/-!
# Repeated changes in an array of accepted rows

The rows Z and Y are arbitrary. No probability law or independence is an
assumption of this counting statement.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Controls
set_option maxHeartbeats 500000

variable {I J : Type} {f : Finset I → Prop} {w t : ℕ}
variable {Z Y : J → Finset I}

/-- A column changed from zero to one in two distinct rows. -/
def Twice (Z Y : J → Finset I) (i : I) : Prop :=
  ∃ j k, j ≠ k ∧ i ∈ Y j \ Z j ∧ i ∈ Y k \ Z k

/-- In each of many rows the whole certificate starts with zeros. -/
def Many [Fintype J] (Z : J → Finset I) (w : ℕ) (S : Finset I) : Prop :=
  w < (univ.filter (fun j => Disjoint (Z j) S)).card

variable [Fintype J]

omit [Fintype J] in
theorem one_change (ok : ∀ j, f (Y j)) {S : Finset I} (no : Rejects f S)
    {j : J} (zero : Disjoint (Z j) S) : ∃ i, i ∈ S ∧ i ∈ Y j \ Z j := by
  have meet : ¬Disjoint (Y j) S := fun h => no (Y j) h (ok j)
  obtain ⟨i,hy,hs⟩ := not_disjoint_iff.mp meet
  exact ⟨i,hs,mem_sdiff.mpr ⟨hy,disjoint_left.mp zero.symm hs⟩⟩

theorem repeated (ok : ∀ j, f (Y j)) {S : Finset I} (no : Rejects f S)
    (size : S.card ≤ w) (rows : Many Z w S) :
    ∃ i ∈ S, Twice Z Y i := by
  let R := univ.filter (fun j => Disjoint (Z j) S)
  have most : S.card < R.card := lt_of_le_of_lt size rows
  have chooseOne (j : {j // j ∈ R}) : ∃ i, i ∈ S ∧ i ∈ Y j.val \ Z j.val :=
    one_change ok no (mem_filter.mp j.property).2
  choose pick chosen using chooseOne
  have more : S.card < R.attach.card := by rwa [card_attach]
  obtain ⟨j,_,k,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    more (f:=pick) (fun a _ => (chosen a).1)
  refine ⟨pick j,(chosen j).1,j.val,k.val,fun h => ne (Subtype.ext h),(chosen j).2,?_⟩
  rw [eq]
  exact (chosen k).2

variable [Fintype I]

def changedColumns (Z Y : J → Finset I) : Finset I :=
  univ.filter (Twice Z Y)

theorem count_many (ok : ∀ j, f (Y j)) {P : Finset I} {F : Finset (Finset I)}
    (packed : Packing f w P F) :
    (F.filter (Many Z w)).card ≤ (changedColumns Z Y).card := by
  let G := F.filter (Many Z w)
  have witness (S : {S // S ∈ G}) : ∃ i ∈ S.val, Twice Z Y i := by
    have h := mem_filter.mp S.property
    have cert := (packed.1 S.val h.1).2
    exact repeated ok cert.2 cert.1 h.2
  choose mark hit twice using witness
  change G.card ≤ _
  rw [← card_attach]
  apply card_le_card_of_injOn mark
  · intro S _
    exact mem_filter.mpr ⟨mem_univ _,twice S⟩
  · intro S _ T _ eq
    apply Subtype.ext
    by_contra ne
    have d := packed.2 S.val (mem_filter.mp S.property).1 T.val
      (mem_filter.mp T.property).1 ne
    apply disjoint_left.mp d (hit S)
    rw [eq]
    exact hit T

/-- Packing and counting for the same section. The packing is fixed
before the row arrays are chosen. -/
theorem rare_rows (inc : Monotone f) (short : Short f w) (pos : ∃ Z, f Z)
    (small : 2^(w*t) * (positives f).card < 2^Fintype.card I) :
    ∃ F : Finset (Finset I), F.card = t ∧ Packing f w ∅ F ∧
      ∀ (Z Y : J → Finset I), (∀ j, f (Y j)) →
        (F.filter (Many Z w)).card ≤ (changedColumns Z Y).card := by
  obtain ⟨F,card,packed⟩ := from_count inc short pos small
  exact ⟨F,card,packed,fun _ _ ok => count_many ok packed⟩

end Direct.Controls
