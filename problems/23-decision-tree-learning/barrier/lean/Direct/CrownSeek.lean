import Direct.CrownMask

/-! The subset and walk searches for enlarging a proposed block. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {S A : Finset I}
  {f : Fb I} {x y z u : Input I} {b : Bool}

theorem seek_mask (base : live (slice f S z)) (yes : slice f S z u = b)
    (hit : marked f S y z u b A) :
    ∃ D ∈ A.powerset, marked f S y z u b D ∧ D.Nonempty ∧
       ∀ k ∈ D, needed f S k := by
  let trials := A.powerset.filter (marked f S y z u b)
  have ha : A ∈ trials := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A), hit⟩
  obtain ⟨D,hD,small⟩ := Finset.exists_min_image trials Finset.card ⟨_,ha⟩
  obtain ⟨sub,mark⟩ := mem_filter.mp hD
  have ne : D.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    have eq : splice D y z = z := by ext k; simp [e,splice]
    exact mark.2 (eq.symm ▸ yes)
  refine ⟨D,sub,mark,ne,mask_forced base mark ?_⟩
  intro R below hr
  have hR : R ∈ trials := mem_filter.mpr
    ⟨mem_powerset.mpr (below.trans (mem_powerset.mp sub)), hr⟩
  rw [eq_of_subset_of_card_le below (small R hR)]

theorem seek_walk (all : ∀ D, D ⊆ A → live (slice f S (splice D y z)))
    (diff : slice f S z u ≠ slice f S (splice A y z) u) :
    ∃ k ∈ A, needed f S k := by
  induction A using Finset.induction_on with
  | empty =>
    have e : splice ∅ y z = z := by ext k; simp [splice]
    exact (diff (by rw [e])).elim
  | @insert k A out ih =>
    have sub := subset_insert k A
    by_cases e : slice f S z u = slice f S (splice A y z) u
    · refine ⟨k,mem_insert_self _ _,edge_forced (all A sub)
        (all _ (Subset.refl _)) (e ▸ diff) ?_⟩
      intro j ne
      simp [splice,ne]
    obtain ⟨i,hi,ok⟩ := ih (fun D h => all D (h.trans sub)) e
    exact ⟨i,sub hi,ok⟩

end Direct.Crown
