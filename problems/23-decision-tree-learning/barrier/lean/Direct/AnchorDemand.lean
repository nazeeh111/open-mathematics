import Direct.AnchorScope

/-! Disjoint sets of coordinates that must each supply a zero pin. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I : Type} [DecidableEq I]

def demand (t : DT I) (a y : Input I) (E : Finset I) (d : ℕ) :=
  t.run (atZero a y E) = true ∧
  ∀ C, cert t C (atZero a y E) → d ≤ ((C ∩ footprint t) \ E).card

theorem also_hard {t : DT I} {a y : Input I} {E : Finset I} {d : ℕ}
    (h : demand t a y E d) : difficult t d a y E := by
  intro D _ lt
  by_contra! u
  have c : cert t (E ∪ D) (atZero a y E) := fun z hz => (u z hz).trans h.1
  have sub : ((E ∪ D) ∩ footprint t) \ E ⊆ D := by
    intro j hj
    obtain ⟨k,ne⟩ := mem_sdiff.mp hj
    exact (mem_union.mp (mem_inter.mp k).1).resolve_left ne
  exact (not_le.mpr lt) ((h.2 _ c).trans (card_le_card sub))

theorem keep {t : DT I} {a y : Input I} {E F : Finset I} {d : ℕ}
    (h : demand t a y E d) (eq : ∀ i ∈ footprint t, i ∈ F ↔ i ∈ E) :
    demand t a y F d := by
  have same : Agrees (footprint t) (atZero a y F) (atZero a y E) := fun i hi => by
    simp [atZero,eq i hi]
  refine ⟨(local_run same).trans h.1,?_⟩
  intro C hc
  have sub : cert t (C ∩ footprint t) (atZero a y E) := by
    intro z hz
    let u := fun j => if j ∈ footprint t then z j else atZero a y F j
    have e : t.run z = t.run u := local_run fun i hi => by simp [u,hi]
    rw [e]
    apply hc
    intro j hj
    by_cases ht : j ∈ footprint t
    · simp [u,ht,hz j (mem_inter.mpr ⟨hj,ht⟩),same j ht]
    simp [u,ht]
  apply (h.2 _ sub).trans
  apply card_le_card
  intro j hj
  obtain ⟨hs,miss⟩ := mem_sdiff.mp hj
  obtain ⟨hc,ht⟩ := mem_inter.mp hs
  exact mem_sdiff.mpr ⟨hc,mt (eq j ht).mp miss⟩

theorem inherit_cost {i : I} {b : Bool} {l r : DT I} {a y : Input I}
    {E : Finset I} {d : ℕ}
    (child : demand l a y E d) (hi : atZero a y E i = b) (clean : i ∉ footprint l) :
    demand (orient i b l r) a y E d := by
  refine ⟨by simpa only [orient_run,hi,if_true] using child.1,?_⟩
  intro C hc
  have h := child.2 _ (project hc hi clean)
  rw [inter_assoc,inter_self] at h
  apply h.trans
  apply card_le_card
  rw [orient_space]
  exact sdiff_subset_sdiff (inter_subset_inter (Subset.refl _)
    (subset_union_left.trans (subset_insert _ _))) (Subset.refl _)

theorem unobserved {i : I} {l r : DT I} {a y : Input I} {E : Finset I} {d : ℕ}
    (child : demand l a y E (d-1)) (inside : E ⊆ footprint l)
    (il : i ∉ footprint l) (ir : i ∉ footprint r) (sep : Disjoint (footprint l) (footprint r))
    (other : canFail r) : demand (orient i (a i) l r) a y E d := by
  have hm : i ∉ E := fun h => il (inside h)
  have bit : atZero a y E i = a i := by simp [atZero,hm]
  refine ⟨(inherit_cost (r := r) child bit il).1,?_⟩
  intro C hc
  have h := child.2 _ (project hc bit il)
  rw [inter_assoc,inter_self] at h
  obtain ⟨j,hj,alt⟩ := must_block hc other ir
  have miss : j ∉ footprint l := by
    rcases alt with rfl | e
    · exact il
    exact disjoint_right.mp sep e
  have ne : j ∉ (C ∩ footprint l) \ E := fun v =>
    miss (mem_inter.mp (mem_sdiff.mp v).1).2
  have has : j ∈ footprint (orient i (a i) l r) := by
    rw [orient_space]
    exact mem_insert.mpr (alt.imp_right fun h => mem_union_right _ h)
  have more : insert j ((C ∩ footprint l) \ E) ⊆
      ((C ∩ footprint (orient i (a i) l r)) \ E) := by
    refine insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hj,has⟩,
      fun e => miss (inside e)⟩,?_⟩
    rw [orient_space]
    exact sdiff_subset_sdiff (inter_subset_inter (Subset.refl _)
      (subset_union_left.trans (subset_insert _ _))) (Subset.refl _)
  have k := card_le_card more
  rw [card_insert_of_not_mem ne] at k
  omega

end Hunt

end Direct.Anchor
