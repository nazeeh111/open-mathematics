import SourceCount
import Upper

namespace Tangrams.Source

theorem indexed_distance {α : Type} {word : Nat → α}
    (good : ∀ n, Separated ((List.range n).map word)) :
    Tangrams.Upper.SourceDistance word := by
  intro i j t hij same
  by_cases hzero : t = 0
  · simp [hzero]
  have ht : 0 < t := by omega
  have hd : 0 < j - i := by omega
  have hsum : i + (j - i) = j := by omega
  apply good (j + t) i (j - i) t hd ht
  refine ⟨by simp [hsum], ?_⟩
  intro k hk
  have hl : i + k < j + t := by omega
  have hr : j + k < j + t := by omega
  simp only [hsum, List.getElem?_map, List.getElem?_range hl, List.getElem?_range hr,
    Option.map_some, Option.some.injEq]
  exact congrArg some (same k hk)

theorem exists_source_distance {q : Nat} (hq : 17 ≤ q) :
    ∃ word : Nat → Fin q, Tangrams.Upper.SourceDistance word := by
  obtain ⟨word, hword⟩ := exists_separated_source_of_le hq
  exact ⟨word, indexed_distance hword⟩

theorem exists_source_distance20 :
    ∃ word : Nat → Fin 20, Tangrams.Upper.SourceDistance word :=
  exists_source_distance (by decide)

#print axioms exists_source_distance20

end Tangrams.Source
