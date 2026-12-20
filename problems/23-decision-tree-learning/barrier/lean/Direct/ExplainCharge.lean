import Direct.ExplainHit

/-! Charging the raw coefficient and the missed terms to a cover. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E L : Type} [Fintype E] [DecidableEq I] [DecidableEq L] {U : Table I E}
  {t : ℕ} {S : Finset I}

/-- Each raw bit charges at most two markers. Each row has a marker and
each incident bit charges at least one of the row's markers. -/
structure Charges (U : Table I E) (A : E → Finset L) (C : I → Finset L) : Prop where
  small : ∀ i, (C i).card ≤ 2
  ne : ∀ e, (A e).Nonempty
  hit : ∀ e i, i ∈ U.B e → ∃ a ∈ C i, a ∈ A e

def covers (A : E → Finset L) (V : Finset L) := ∀ e, ∃ a ∈ V, a ∈ A e

theorem Charges.cover {A : E → Finset L} {C : I → Finset L}
    (cost : U.Charges A C) (S : Finset I) :
    ∃ V, covers A V ∧ V.card ≤ 2 * S.card + (U.misses S).card := by
  let a := fun e => (cost.ne e).choose
  let V := S.biUnion C
  let W := (U.misses S).image a
  refine ⟨V ∪ W,?_,?_⟩
  · intro e
    by_cases miss : Disjoint (U.B e) S
    · have mem : e ∈ U.misses S := mem_filter.mpr ⟨mem_univ _,miss⟩
      exact ⟨a e,mem_union_right _ (mem_image_of_mem a mem),(cost.ne e).choose_spec⟩
    obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp miss
    obtain ⟨b,hb,good⟩ := cost.hit e i hi
    exact ⟨b,mem_union_left _ (mem_biUnion.mpr ⟨i,hs,hb⟩),good⟩
  have bound : V.card ≤ 2 * S.card := by
    refine card_biUnion_le.trans ?_
    simpa [mul_comm] using sum_le_card_nsmul S (fun i => (C i).card) 2
      (fun i _ => cost.small i)
  exact (card_union_le V W).trans (Nat.add_le_add bound card_image_le)

variable {K J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Field K]
  {p : Finset I → Finset J → K} {m : Map J Bool} {b : Bool}

theorem Thin.marker_cover {A : E → Finset L} {C : I → Finset L}
    (h : U.Thin t) (cost : U.Charges A C) (low : totalBelow t p)
    (ne : ∃ X Z, p X Z ≠ 0) (good : U.Accurate t p m b) :
    ∃ V, covers A V ∧ V.card ≤ 2*t := by
  obtain ⟨S,T,_,short,two⟩ := h.obtain_hit low ne good
  obtain ⟨V,hv,small⟩ := cost.cover S
  exact ⟨V,hv,by omega⟩

end Table

end Direct.Explain
