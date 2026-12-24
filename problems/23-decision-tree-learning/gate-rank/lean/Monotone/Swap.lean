import Mathlib.Data.Finset.Card

/-! The interpolation step on sorted rows. An unsuccessful row comparison
forces a pair that uses a genuine exception, with both slots still unmarked. -/

namespace CubeTree.Swaps
open Finset
variable {I : Type} [DecidableEq I] {f : Finset I → Bool}
    {K E X Y : Finset I}

def Agree (K X Y : Finset I) : Prop := ∀ i ∈ K, i ∈ X ↔ i ∈ Y

def CountGate (f : Finset I → Bool) (E : Finset I) : Prop :=
  ∀ X Y : Finset I, Agree E X Y → X.card = Y.card → f X = f Y

def Witness (f : Finset I → Bool) (K : Finset I) (i j : I) : Prop :=
  i ∉ K ∧ j ∉ K ∧ ∃ X, i ∈ X ∧ j ∉ X ∧ f X ≠ f (insert j (X.erase i))

omit [DecidableEq I] in
private lemma pick (h : X.card = Y.card) (hne : X ≠ Y) : ∃ i ∈ X, i ∉ Y := by
  by_contra! hno
  exact hne (eq_of_subset_of_card_le (fun i hi => hno i hi) h.ge)

private lemma keep {i j : I} (hi : i ∉ K) (hj : j ∉ K) :
    Agree K X (insert j (X.erase i)) := by
  intro a ha
  have hai : a ≠ i := fun eq => hi (eq ▸ ha)
  have haj : a ≠ j := fun eq => hj (eq ▸ ha)
  simp [mem_erase, hai, haj]

private lemma swappedCard {i j : I} (hi : i ∈ X) (hj : j ∉ X) :
    (insert j (X.erase i)).card = X.card := by
  have m : j ∉ X.erase i := fun v => hj (mem_erase.mp v).2
  have p := card_pos.mpr ⟨i,hi⟩
  rw [card_insert_of_not_mem m, card_erase_of_mem hi]
  omega

/-- A swap path to a sorted representative encounters a witness if labels differ. -/
theorem locate {X : Finset I} (same : Agree K X Y) (n : X.card = Y.card) (bad : f X ≠ f Y) :
    ∃ i j, Witness f K i j := by
  have ne : X ≠ Y := fun eq => bad (congrArg f eq)
  obtain ⟨i,hi,ni⟩ := pick n ne
  obtain ⟨j,hj,nj⟩ := pick n.symm ne.symm
  have ki : i ∉ K := fun k => ni ((same i k).mp hi)
  have kj : j ∉ K := fun k => nj ((same j k).mpr hj)
  let Z := insert j (X.erase i)
  by_cases g : f X = f Z
  · have sz : Agree K Z Y := fun v hv => ((keep ki kj) v hv).symm.trans (same v hv)
    have nz : Z.card = Y.card := (swappedCard hi nj).trans n
    have bz : f Z ≠ f Y := fun eq => bad (g.trans eq)
    exact locate sz nz bz
  · exact ⟨i,j,ki,kj,X,hi,nj,g⟩
termination_by (X \ Y).card
decreasing_by
  apply card_lt_card
  have sub : Z \ Y ⊆ X \ Y := by
    intro v hv
    obtain ⟨hm,hy⟩ := mem_sdiff.mp hv
    rcases mem_insert.mp hm with rfl | m
    · exact (hy hj).elim
    · exact mem_sdiff.mpr ⟨(mem_erase.mp m).2,hy⟩
  apply (ssubset_iff_of_subset sub).mpr
  refine ⟨i,mem_sdiff.mpr ⟨hi,ni⟩,?_⟩
  intro hm
  rcases mem_insert.mp (mem_sdiff.mp hm).1 with h | h
  · exact ni (h.symm ▸ hj)
  · exact (mem_erase.mp h).1 rfl

lemma genuine {i j : I} (trueGate : CountGate f E) (w : Witness f K i j) :
    i ∈ E ∨ j ∈ E := by
  obtain ⟨_,_,X,hi,hj,bad⟩ := w
  by_contra! h
  exact bad (trueGate _ _ (keep h.1 h.2) (swappedCard hi hj).symm)

private lemma gain {i : I} {T : Finset I} (ki : i ∉ K) (ei : i ∈ E) (ti : i ∈ T)
    (sub : K ⊆ T) : (K ∩ E).card < (T ∩ E).card := by
  apply card_lt_card
  have le : K ∩ E ⊆ T ∩ E :=
    fun _ hx => mem_inter.mpr ⟨sub (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  exact (ssubset_iff_of_subset le).mpr ⟨i,mem_inter.mpr ⟨ti,ei⟩,
    fun m => ki (mem_inter.mp m).1⟩

/-- Marking both slots preserves the charging invariant for every true gate. -/
theorem mark {i j : I} (trueGate : CountGate f E) (w : Witness f K i j)
    (old : K.card ≤ 2 * (K ∩ E).card) :
    (insert i (insert j K)).card ≤ 2 * (insert i (insert j K) ∩ E).card := by
  have sub : K ⊆ insert i (insert j K) := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have h : (K ∩ E).card < (insert i (insert j K) ∩ E).card := by
    rcases genuine trueGate w with he | he
    · exact gain w.1 he (mem_insert_self _ _) sub
    · exact gain w.2.1 he (mem_insert_of_mem (mem_insert_self _ _)) sub
  have := card_insert_le i (insert j K)
  have := card_insert_le j K
  omega

theorem bound (inv : K.card ≤ 2 * (K ∩ E).card) : K.card ≤ 2 * E.card :=
  inv.trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))

end CubeTree.Swaps
