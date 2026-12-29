import Direct.GroupsLink

/-!
Lost roles and repairs. The block merger uses repair vertices twice.
For a conflict of several groups the no word may have different ways
to restore a one. A selected role and each of its substitutes then
have to be in a single factor.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Groups

variable {I A : Type} [DecidableEq I] {r : ℕ} {own : I → A}
    {g : A → Finset I → Prop} {f : Finset I → Prop}
    {p x y z : Finset I} {j : I}

theorem Split.lost (h : Split r own g f) (base : f p) (no : ¬ f x)
    (yes : f (insert j x)) : ∃ i ∈ p, i ∉ x ∧ own i = own j := by
  obtain ⟨a, fail⟩ := not_forall.mp (mt (h.2 _).mpr no)
  have ja := h.demand _ fail yes
  obtain ⟨s, sp, _, used, force⟩ := h.1 a p ((h.2 p).mp base a)
  by_contra bad
  apply fail
  apply force
  intro i hi
  exact Classical.byContradiction fun miss =>
    bad ⟨i, sp hi, miss, (used i hi).trans ja.symm⟩

theorem Split.repair (h : Split r own g f) {loss added : Finset I}
    (base : f p) (fresh : j ∈ added)
    (repair : f ((p \ loss) ∪ added))
    (needed : ¬ f ((p \ loss) ∪ (added.erase j))) :
    ∃ i ∈ loss, own i = own j := by
  have gain : f (insert j ((p \ loss) ∪ (added.erase j))) := by
    have eq : insert j ((p \ loss) ∪ (added.erase j)) = (p \ loss) ∪ added := by
      ext i
      by_cases same : i = j
      · subst i; simp [fresh]
      · simp [same]
    exact eq.symm ▸ repair
  obtain ⟨i, ip, im, own'⟩ := h.lost base needed gain
  have miss : i ∈ loss := Classical.byContradiction fun neg =>
    im (mem_union_left _ (mem_sdiff.mpr ⟨ip,neg⟩))
  exact ⟨i, miss, own'⟩

theorem Split.replace (h : Split r own g f) {i a : I} {added : Finset I}
    (base : f p) (refused : ¬ f x) (first : f (insert i x))
    (change : ∀ b ∈ added, f (insert b x))
    (miss : ¬ f (p.erase a)) (gain : f (p.erase a ∪ added)) :
    own a = own i := by
  obtain ⟨u, fail⟩ := not_forall.mp (mt (h.2 _).mpr miss)
  have ap : a ∈ p := by
    by_contra lost
    rw [erase_eq_of_not_mem lost] at miss
    exact miss base
  have eq := h.demand u fail (i := a) (by rw [insert_erase ap]; exact base)
  obtain ⟨s, sub, _, used, force⟩ := h.1 u _ ((h.2 _).mp gain u)
  by_contra different
  apply fail
  apply force
  intro b hb
  rcases mem_union.mp (sub hb) with inside | out
  · exact inside
  · have bi := h.link refused (change _ out) first
    exact (different (eq.trans ((used _ hb).symm.trans bi))).elim

end Direct.Groups
