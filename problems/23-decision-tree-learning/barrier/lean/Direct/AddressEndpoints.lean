import Direct.AddressOptions

/-!
# When the table test fails, some candidate is a control
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Address

variable {I : Type} {f : Finset I → Prop} {U C P X Y : Finset I} {i j : I}

def Supports (f : Finset I → Prop) (S : Finset I) : Prop :=
  ∀ X, f X ↔ f (X ∩ S)

def Fits (f : Finset I → Prop) (U : Finset I) (m : ℕ) : Prop :=
  ∃ S ⊆ U, S.card ≤ m ∧ Supports f S

def Width (f : Finset I → Prop) (C : Finset I) (w : ℕ) : Prop :=
  ∀ A ⊆ C, ∃ S, Disjoint S C ∧ S.card ≤ w ∧
    ∀ X, Disjoint X C → (f (A ∪ X) ↔ f (A ∪ (X ∩ S)))

structure Addressed (f : Finset I → Prop) (U C : Finset I) (b w : ℕ) : Prop where
  inc : Monotone f
  used : Supports f U
  sub : C ⊆ U
  count : C.card ≤ b
  flat : Flat f C
  width : Width f C w

theorem Supports.both (a : Supports f U) (b : Supports f X) :
    Supports f (U ∩ X) := by
  intro Z
  rw [← inter_assoc]
  exact (a Z).trans (b _)

theorem fit_union {b w : ℕ} (h : Addressed f U C b w)
    (A : Finset I) (a : A ⊆ C)
    (same : ∀ B ⊆ C, f B ∨ (∀ Y, Disjoint Y C → ¬ f (B ∪ Y)) ∨
      ∀ Y, Disjoint Y C → (f (B ∪ Y) ↔ f (A ∪ Y))) :
    Fits f U (b+w) := by
  obtain ⟨S,_,small,read⟩ := h.width A a
  have support : Supports f (C ∪ S) := by
    intro Z
    let B := Z ∩ C
    let Y := Z \ C
    have bs : B ⊆ C := inter_subset_right
    have ys : Disjoint Y C := disjoint_sdiff.symm
    have low : B ∪ Y = Z := decomposition _ _
    have high : B ∪ (Y ∩ S) = Z ∩ (C ∪ S) := by
      ext x
      simp [B,Y]; tauto
    rw [← low,show (B ∪ Y) ∩ (C ∪ S) = B ∪ (Y ∩ S) from
      by rw [low,high]]
    have ys' : Disjoint (Y ∩ S) C := Disjoint.mono_left inter_subset_left ys
    rcases same B bs with o|z|e
    · exact iff_of_true (h.inc subset_union_left o) (h.inc subset_union_left o)
    · exact iff_of_false (z _ ys) (z _ ys')
    · exact (e _ ys).trans ((read _ ys).trans (e _ ys').symm)
  refine ⟨U ∩ (C ∪ S),inter_subset_left,?_,h.used.both support⟩
  exact (card_le_card inter_subset_right).trans
    ((card_union_le C S).trans (Nat.add_le_add h.count small))

/-- If the relevant set is too large for the current budget, there must
be more than one live rule. In particular the extreme sections are constant. -/
theorem endpoints {b w : ℕ} (h : Addressed f U C b w)
    (large : ¬Fits f U (b+w)) :
    f C ∧ ∀ Y, Disjoint Y C → ¬ f Y := by
  constructor
  · by_contra neg
    apply large
    apply fit_union h C Subset.rfl
    intro B bs
    rcases h.flat B C bs Subset.rfl with u|z|e
    · exact (neg u).elim
    · exact .inr (.inl z)
    · exact .inr (.inr e)
  · intro Y ext pos
    apply large
    apply fit_union h ∅ (empty_subset _)
    intro B bs
    rcases h.flat ∅ B (empty_subset _) bs with u|z|e
    · exact .inl u
    · exact (z Y ext (by simpa using pos)).elim
    · exact .inr (.inr fun X x => (e X x).symm)

theorem can_split {b w : ℕ} (h : Addressed f U C b w)
    (large : ¬Fits f U (b+w)) : ∃ i ∈ options f U, i ∈ C := by
  obtain ⟨top,bot⟩ := endpoints h large
  exact options_hit h.inc h.flat top bot h.sub

end Direct.Address
