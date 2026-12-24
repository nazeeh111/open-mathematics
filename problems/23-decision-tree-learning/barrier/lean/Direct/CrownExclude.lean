import Direct.CrownLift

/-! One exchange in either polarity fixes the cell of a surviving pair. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

open Direct.Compare

variable {I : Type} [DecidableEq I] [Fintype I] {f : Labels I} {b : Bool}
    {A X C : Finset I} {i : I}

def replaceable (f : Labels I) (b : Bool) (C A : Finset I) (i : I) :=
  ∃ j ∈ C \ A, Compare.phase f b (insert i (C.erase j))

theorem cannot_fix (up : Monotone f) (p : projects f b A X C)
    (swap : replaceable f b C A i) : i ∉ favorablePins A X b := by
  rintro chosen
  obtain ⟨j,hj,yes⟩ := swap
  have le : insert i (C.erase j) ⊆ (C \ A).erase j ∪ favorablePins A X b := by
    intro k hk
    rcases mem_insert.mp hk with e|mem
    · exact mem_union_right _ (by rwa [e])
    obtain ⟨ne,kc⟩ := mem_erase.mp mem
    by_cases ka : k ∈ A
    · exact mem_union_right _ (p.1 (mem_inter.mpr ⟨kc,ka⟩))
    exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨kc,ka⟩⟩)
  have s := p.2.2.2 _ (erase_subset _ _) (phase_mono up b le yes)
  exact (mem_erase.mp (s hj)).1 rfl

def coversPair (f : Labels I) (P N A : Finset I) : Prop :=
  ∀ i ∈ A, i ∉ P → i ∉ N → replaceable f true P A i ∨ replaceable f false N A i

variable {P N Y : Finset I}

theorem decisive (up : Monotone f) (ok : coversPair f P N A)
    (p : projects f true A X P) (q : projects f false A X N)
    (r : projects f true A Y P) (s : projects f false A Y N)
    (sub : X ⊆ A) : X ⊆ Y := by
  intro i ix
  have ia := sub ix
  by_cases ip : i ∈ P
  · exact r.1 (mem_inter.mpr ⟨ip,ia⟩)
  have outside : i ∉ N := fun ip' =>
    (mem_sdiff.mp (show i ∈ A \ X from q.1 (mem_inter.mpr ⟨ip',ia⟩))).2 ix
  rcases ok i ia ip outside with l|d
  · exact (cannot_fix up p l ix).elim
  exact by_contra fun out => cannot_fix up s d (mem_sdiff.mpr ⟨ia,out⟩)

theorem unique_cell (up : Monotone f) (ok : coversPair f P N A)
    (p : projects f true A X P) (q : projects f false A X N)
    (r : projects f true A Y P) (s : projects f false A Y N)
    (x : X ⊆ A) (y : Y ⊆ A) : X = Y :=
  Subset.antisymm (decisive up ok p q r s x) (decisive up ok r s p q y)

end Direct.Crown
