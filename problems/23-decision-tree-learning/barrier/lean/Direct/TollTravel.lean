import Direct.TollLink

/-! A nonempty closed family of maximal independent sets contains them all. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {E : Finset (Finset I)}
    {B U W T : Finset I}

def fullSet (E : Finset (Finset I)) (U : Finset I) :=
  freeSet E U ∧ ∀ V, U ⊆ V → freeSet E V → V ⊆ U

def minimalSet (E : Finset (Finset I)) (B : Finset I) :=
  meets E B ∧ ∀ D ⊆ B, meets E D → B ⊆ D

omit [Fintype I] [DecidableEq I] in
theorem shrink_hit (h : meets E W) : ∃ B ⊆ W, minimalSet E B := by
  let L := W.powerset.filter (meets E)
  have all : L.Nonempty := ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨B,b,least⟩ := exists_min_image L Finset.card all
  obtain ⟨sub,m⟩ := mem_filter.mp b
  have within := mem_powerset.mp sub
  refine ⟨B,within,m,?_⟩
  intro C small hit
  have p : C ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (small.trans within),hit⟩
  rw [eq_of_subset_of_card_le small (least _ p)]

omit [DecidableEq I] in
theorem grow_free (h : freeSet E W) : ∃ T, W ⊆ T ∧ fullSet E T := by
  let L := univ.filter (fun V => W ⊆ V ∧ freeSet E V)
  have start : L.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,Subset.rfl,h⟩⟩
  obtain ⟨T,t,largest⟩ := exists_max_image L Finset.card start
  obtain ⟨sub,b⟩ := (mem_filter.mp t).2
  refine ⟨T,sub,b,?_⟩
  intro C big free
  have hi : C ∈ L := mem_filter.mpr ⟨mem_univ _,sub.trans big,free⟩
  rw [eq_of_subset_of_card_le big (largest _ hi)]

def neighbor (E : Finset (Finset I)) (U W : Finset I) :=
  fullSet E W ∧ ∃ i ∉ U, ∃ B ⊆ U, minimalSet (faces E U i) B ∧ insert i (U \ B) ⊆ W

theorem closer (a : fullSet E U) (b : fullSet E T) (ne : U ≠ T) :
    ∃ W, neighbor E U W ∧ (U ∩ T).card < (W ∩ T).card := by
  have c : ¬T ⊆ U := by
    intro le
    exact ne (Subset.antisymm (b.2 _ le a.1) le)
  obtain ⟨i,it,out⟩ := not_subset.mp c
  obtain ⟨B,sub,d⟩ := shrink_hit (opposite_hits (U := U) b.1 it)
  obtain ⟨W,g,complete⟩ := grow_free (restores a.1 d.1)
  exact ⟨W,⟨complete,i,out,B,sub.trans sdiff_subset,d,g⟩,improves out it sub g⟩

theorem closed (K : Finset (Finset I)) (reach : ∀ U ∈ K, ∀ W, neighbor E U W → W ∈ K)
    (valid : ∀ U ∈ K, fullSet E U) (start : K.Nonempty) (b : fullSet E T) :
    T ∈ K := by
  obtain ⟨U,u,most⟩ := exists_max_image K (fun C => (C ∩ T).card) start
  by_cases eq : U = T
  · rwa [← eq]
  obtain ⟨W,w,step⟩ := closer (valid _ u) b eq
  exact (Nat.not_lt.mpr (most _ (reach _ u _ w)) step).elim

end Direct.Toll
