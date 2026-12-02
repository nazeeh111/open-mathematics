namespace StarChromaticIndex

/-- Four colors use at most two distinct values if two palette entries cover them.
    The entries may coincide, so the predicate also includes monochromatic words. -/
def UsesAtMostTwo {Color : Type u} (a b c d : Color) : Prop :=
  ∃ x y, (a = x ∨ a = y) ∧ (b = x ∨ b = y) ∧
    (c = x ∨ c = y) ∧ (d = x ∨ d = y)

/-- Proper consecutive colors on four edges use at most two values exactly
    when the colors of the first and third, and of the second and fourth, match.
    Applies to the ordered colors on a path or a cycle. A properly colored cycle
    also has distinct colors on the closing pair, a hypothesis this proof does not need. -/
theorem usesAtMostTwo_iff_alternates {Color : Type u} (a b c d : Color)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    UsesAtMostTwo a b c d ↔ a = c ∧ b = d := by
  constructor
  · rintro ⟨x, y, ha, hb, hc, hd⟩
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact False.elim (hab rfl) |
        exact False.elim (hbc rfl) | exact False.elim (hcd rfl)
  · rintro ⟨hac, hbd⟩
    exact ⟨a, b, Or.inl rfl, Or.inr rfl, Or.inl hac.symm, Or.inr hbd.symm⟩

end StarChromaticIndex

#print axioms StarChromaticIndex.usesAtMostTwo_iff_alternates
