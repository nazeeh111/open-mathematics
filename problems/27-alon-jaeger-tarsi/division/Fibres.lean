import Std

/-! Four affine obstructions on a vertical fibre cannot cover it.
The displayed equations use residues modulo 5. -/
namespace AJT.Division
abbrev F := Fin 5

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem hole (a b c d : F) :
    ∃ y : F, y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d := by
  have e : ∀ a b c d : Fin 5,
      (0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c ∧ 0 ≠ d) ∨
      (1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c ∧ 1 ≠ d) ∨
      (2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c ∧ 2 ≠ d) ∨
      (3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c ∧ 3 ≠ d) ∨
      (4 ≠ a ∧ 4 ≠ b ∧ 4 ≠ c ∧ 4 ≠ d) := by decide +kernel
  rcases e a b c d with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

theorem spare : ∀ a b c u v : F,
    a ≠ b → a ≠ c → b ≠ c →
    (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) ∨ (c ≠ u ∧ c ≠ v) := by
  intro a b c u v ab ac bc
  by_cases au : a = u
  · subst u
    by_cases bv : b = v
    · exact Or.inr (Or.inr ⟨Ne.symm ac, bv ▸ Ne.symm bc⟩)
    exact Or.inr (Or.inl ⟨Ne.symm ab,bv⟩)
  by_cases av : a = v
  · subst v
    by_cases bu : b = u
    · exact Or.inr (Or.inr ⟨bu ▸ Ne.symm bc, Ne.symm ac⟩)
    exact Or.inr (Or.inl ⟨bu,Ne.symm ab⟩)
  exact Or.inl ⟨au,av⟩

/-- A triangle among the graphs together with two forbidden
verticals leaves a point outside all seven lines. The two
other graphs are arbitrary functions. -/
theorem triangle (f g h i j : F → F) (a b c u v : F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : f a = g a) (hb : f b = h b) (hc : g c = h c) :
    ∃ x y : F, x ≠ u ∧ x ≠ v ∧ y ≠ f x ∧ y ≠ g x ∧ y ≠ h x ∧
      y ≠ i x ∧ y ≠ j x := by
  rcases spare a b c u v ab ac bc with r|r|r
  · obtain ⟨y,hf,hh,hi,hj⟩ := hole (f a) (h a) (i a) (j a)
    exact ⟨a,y,r.1,r.2,hf,ha ▸ hf,hh,hi,hj⟩
  · obtain ⟨y,hf,hg,hi,hj⟩ := hole (f b) (g b) (i b) (j b)
    exact ⟨b,y,r.1,r.2,hf,hg,hb ▸ hf,hi,hj⟩
  · obtain ⟨y,hf,hg,hi,hj⟩ := hole (f c) (g c) (i c) (j c)
    exact ⟨c,y,r.1,r.2,hf,hg,hc ▸ hg,hi,hj⟩

#print axioms hole
#print axioms spare
#print axioms triangle

end AJT.Division
