import Direct.CrownPort

/-! Completing a neighboring independent set determines the entire deleted transversal. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] {E : Finset (Finset I)}
    {B U W T : Finset I} {i : I}

def freeSet (E : Finset (Finset I)) (U : Finset I) :=
  ∀ e ∈ E, ¬e ⊆ U

def meets (E : Finset (Finset I)) (B : Finset I) :=
  ∀ e ∈ E, ∃ i ∈ e, i ∈ B

def faces (E : Finset (Finset I)) (U : Finset I) (i : I) :=
  ((E.filter fun e => i ∈ e ∧ e ⊆ insert i U).image (fun e => e.erase i))

omit [DecidableEq I] in
theorem freeSet.less (h : freeSet E U) (a : W ⊆ U) : freeSet E W :=
  fun _ p e => h _ p (e.trans a)

theorem restores (old : freeSet E U) (h : meets (faces E U i) B) :
    freeSet E (insert i (U \ B)) := by
  intro A e sub
  have inside : A ⊆ insert i U := sub.trans (insert_subset_insert i sdiff_subset)
  have claim : i ∈ A := by
    by_contra off
    exact old A e (fun j hj => (mem_insert.mp (inside hj)).resolve_left (by rintro rfl;exact off hj))
  have link : A.erase i ∈ faces E U i :=
    mem_image.mpr ⟨A,mem_filter.mpr ⟨e,claim,inside⟩,rfl⟩
  obtain ⟨j,hj,hb⟩ := h _ link
  obtain ⟨ne,a⟩ := mem_erase.mp hj
  exact (mem_sdiff.mp ((mem_insert.mp (sub a)).resolve_left ne)).2 hb

theorem opposite_hits (h : freeSet E W) (u : i ∈ W) :
    meets (faces E U i) (U \ W) :=
  by
    intro A p
    obtain ⟨C,t,rfl⟩ := mem_image.mp p
    obtain ⟨e,_,s⟩ := mem_filter.mp t
    by_contra no
    apply h C e
    intro j hj
    by_cases same : j = i
    · exact same.symm ▸ u
    by_contra off
    exact no ⟨j,mem_erase.mpr ⟨same,hj⟩,
      mem_sdiff.mpr ⟨(mem_insert.mp (s hj)).resolve_left same,off⟩⟩

theorem recovered (minimal : ∀ D ⊆ B, meets (faces E U i) D → B ⊆ D)
    (ok : freeSet E W) (grows : insert i (U \ B) ⊆ W) :
    U \ W = B := by
  have sub : U \ W ⊆ B := by
    intro j e
    obtain ⟨h,no⟩ := mem_sdiff.mp e
    exact by_contra fun p => no (grows (mem_insert_of_mem (mem_sdiff.mpr ⟨h,p⟩)))
  exact Subset.antisymm sub (minimal _ sub (opposite_hits ok (grows (mem_insert_self ..))))

theorem improves (missing : i ∉ U) (yes : i ∈ T) (avoid : B ⊆ U \ T)
    (grows : insert i (U \ B) ⊆ W) :
    (U ∩ T).card < (W ∩ T).card := by
  apply card_lt_card
  constructor
  · intro j h
    obtain ⟨here,t⟩ := mem_inter.mp h
    have free : j ∉ B := fun v => (mem_sdiff.mp (avoid v)).2 t
    exact mem_inter.mpr ⟨grows (mem_insert_of_mem (mem_sdiff.mpr ⟨here,free⟩)),t⟩
  intro back
  exact missing (mem_inter.mp (back (mem_inter.mpr ⟨grows (mem_insert_self ..),yes⟩))).1

end Direct.Toll
