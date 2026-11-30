import Std

namespace SteinbergInterpolation

/-- A monomial is specified by its list of variable factors, with repetitions.
Only membership and length enter these statements, so the order is immaterial. -/
def Hits {α : Type} (B : α → Prop) (m : List α) : Prop := ∃ x ∈ m, B x

/-- Distinct, disjoint blocks require distinct occurrences among the factors. -/
theorem degree_ge_blocks {α : Type} (blocks : List (α → Prop)) (m : List α)
    (disjoint : blocks.Pairwise (fun B C => ∀ x, B x → C x → False))
    (hits : ∀ B ∈ blocks, Hits B m) : blocks.length ≤ m.length := by
  classical
  induction blocks generalizing m with
  | nil => simp
  | cons B bs ih =>
    obtain ⟨x,hx,hB⟩ := hits B (by simp)
    have hd := List.pairwise_cons.mp disjoint
    have remaining (C) (hC : C ∈ bs) : Hits C (m.erase x) := by
      obtain ⟨y,hy,hCy⟩ := hits C (by simp [hC])
      have hne : y ≠ x := by
        rintro rfl
        exact hd.1 C hC y hB hCy
      exact ⟨y, (List.mem_erase_of_ne hne).mpr hy, hCy⟩
    have bound := ih (m.erase x) hd.2 remaining
    rw [List.length_erase_of_mem hx] at bound
    have pos : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- In a formal polynomial, zeroing a block preserves the coefficients of
every monomial avoiding that block. If all block restrictions vanish and
all nonzero coefficients have degree below the number of disjoint blocks,
then all coefficients vanish. The inputs are coefficient statements rather
than pointwise identities of polynomial functions. -/
theorem coefficients_vanish {α K : Type} [Zero K] (coeff : List α → K)
    (blocks : List (α → Prop))
    (disjoint : blocks.Pairwise (fun B C => ∀ x, B x → C x → False))
    (degree : ∀ m, coeff m ≠ 0 → m.length < blocks.length)
    (restrictions : ∀ B ∈ blocks, ∀ m, (¬ Hits B m) → coeff m = 0) :
    ∀ m, coeff m = 0 := by
  intro m
  apply Classical.byContradiction
  intro nonzero
  have hits (B) (hB : B ∈ blocks) : Hits B m := by
    apply Classical.byContradiction
    intro misses
    exact nonzero (restrictions B hB m misses)
  exact (Nat.not_le_of_lt (degree m nonzero)) (degree_ge_blocks blocks m disjoint hits)

#print axioms degree_ge_blocks
#print axioms coefficients_vanish
end SteinbergInterpolation
