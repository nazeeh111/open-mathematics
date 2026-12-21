import Direct.CompareSwap

/-! Monotone terminal counts, favorable contexts and downward enumeration. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def terminal (f : Labels I) (b : Bool) (V : Finset I) (j : I) (X : Finset I) : Prop :=
  X ⊆ V ∧ j ∈ X ∧ phase f b X ∧ ¬phase f b (X.erase j)

def bucket (f : Labels I) (K : Bool → ListOf I) (V : Finset I) (j : I) :=
  univ.filter fun p : Bool × Finset I => terminal f p.1 V j p.2 ∧ generates (K p.1) p.2

theorem monotone_bucket (f : Labels I) {K H : Bool → ListOf I}
    (h : ∀ b, K b ⊆ H b) {V W : Finset I} (sub : V ⊆ W) (j : I) :
    bucket f K V j ⊆ bucket f H W j := by
  intro p hp
  obtain ⟨⟨a,b,c,d⟩,C,hC,cx⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,⟨a.trans sub,b,c,d⟩,C,h _ hC,cx⟩

def full (f : Labels I) (b : Bool) := univ.filter (minimal f b)

theorem full_bucket {f : Labels I} {V : Finset I} {j : I} {p : Bool × Finset I} :
    p ∈ bucket f (full f) V j ↔ terminal f p.1 V j p.2 := by
  constructor
  · exact fun h => (mem_filter.mp h).2.1
  intro h
  obtain ⟨C,le,good⟩ := shrink h.2.2.1
  exact mem_filter.mpr ⟨mem_univ _,h,C,mem_filter.mpr ⟨mem_univ _,good⟩,le⟩

/-- Enumerate a downward-closed family above a single known term. -/
def permitted (f : Labels I) (b : Bool) (V C : Finset I) (j : I) (E : Finset I) : Prop :=
  E ⊆ V \ C ∧ ¬ phase f b ((C ∪ E).erase j)

theorem down_set {f : Labels I} {b : Bool} {V C E D : Finset I} {j : I}
    (up : Monotone f) (v : permitted f b V C j E) (sub : D ⊆ E) :
    permitted f b V C j D := by
  refine ⟨sub.trans v.1,fun h => v.2 (phase_mono up b ?_ h)⟩
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact mem_erase.mpr ⟨ne,mem_union.mpr ((mem_union.mp mem).imp id (fun h => sub h))⟩

theorem term_patterns {f : Labels I} {b : Bool} {V C : Finset I} {j : I}
    (up : Monotone f) (h : minimal f b C) (n : C ⊆ V) (inc : j ∈ C)
    {X : Finset I} (e : C ⊆ X) :
    terminal f b V j X ↔ permitted f b V C j (X \ C) := by
  unfold permitted
  rw [union_comm C,sdiff_union_of_subset e]
  constructor
  · exact fun v => ⟨sdiff_subset_sdiff v.1 Subset.rfl,v.2.2.2⟩
  intro v
  refine ⟨?_,e inc,phase_mono up b e h.1,v.2⟩
  intro i hi
  by_cases c : i ∈ C
  · exact n c
  exact (mem_sdiff.mp (v.1 (mem_sdiff.mpr ⟨hi,c⟩))).1

theorem hit_last {f : Labels I} {K : Bool → ListOf I} {p : Bool × Finset I}
    {V : Finset I} {j : I} (up : Monotone f)
    (good : ∀ b, K b ⊆ full f b) (h : p ∈ bucket f K V j) :
    ∃ C ∈ K p.1, j ∈ C ∧ C ⊆ p.2 ∧ permitted f p.1 V C j (p.2 \ C) := by
  obtain ⟨t,C,hC,le⟩ := (mem_filter.mp h).2
  have u := (mem_filter.mp (good _ hC)).2
  have trace : Trace f K p.1 C p.2 j := ⟨hC,u,le,t.2.2.2⟩
  have a := final_pin trace up
  exact ⟨C,hC,a,le,(term_patterns up u (le.trans t.1) a le).mp t⟩

end Direct.Compare
