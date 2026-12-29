import Direct.GroupsRule

/-!
Two positions whose separate restorations rescue the same no word must
belong to a common factor. At a yes word each participating factor can
account for at most r individually necessary high positions.
-/
open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I A : Type} [DecidableEq I] {r : ℕ} {own : I → A} {g : A → Finset I → Prop}
    {f : Finset I → Prop} {i j : I} {x : Finset I}

theorem Split.demand (h : Split r own g f) (a : A) (no : ¬ g a x)
    (yes : f (insert i x)) : own i = a := by
  obtain ⟨s, sub, _, on, force⟩ := h.1 a _ ((h.2 _).mp yes a)
  by_cases hit : i ∈ s
  · exact on i hit
  exfalso
  apply no
  apply force
  intro j hj
  rcases mem_insert.mp (sub hj) with same | jx
  · exact False.elim (hit (same ▸ hj))
  · exact jx

theorem Split.link (h : Split r own g f) (no : ¬ f x)
    (a : f (insert i x)) (b : f (insert j x)) : own i = own j := by
  obtain ⟨u, miss⟩ := not_forall.mp (mt (h.2 x).mpr no)
  exact (h.demand u miss a).trans (h.demand u miss b).symm

theorem Split.count (h : Split r own g f) {p : Finset I}
    (yes : f p) (need : ∀ i ∈ p, ¬ f (p.erase i))
    (s : Finset I) (sub : s ⊆ p) (a : A)
    (same : ∀ i ∈ s, own i = a) : s.card ≤ r := by
  obtain ⟨t, tp, bound, _, force⟩ := h.1 a _ ((h.2 _).mp yes a)
  suffices s ⊆ t from (card_le_card this).trans bound
  intro i si
  obtain ⟨u, miss⟩ := not_forall.mp (mt (h.2 (p.erase i)).mpr (need i (sub si)))
  have hia := h.demand u miss (i := i) (by rw [insert_erase (sub si)]; exact yes)
  have ua := hia.symm.trans (same i si)
  rw [ua] at miss
  by_contra n
  apply miss
  apply force
  intro j tj
  exact mem_erase.mpr ⟨fun e => n (e ▸ tj), tp tj⟩

end Direct.Groups
