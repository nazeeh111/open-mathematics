import Direct.Table
import Direct.Sampler

/-! The sampled points and one random table are drawn before
the learner uses any randomness. Every good draw is valid for all
small row sets at once. -/

open Finset
open scoped Classical

namespace Direct.Count

abbrev Draw (P B I L A : Type) := BlockPoints B I P × Enc I L A

variable {P B I L A V : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A] [DecidableEq A]

def sampled (code : (V → Bit) → P → Bit) (d : Draw P B I L A) :
    Scheme V P B L A I := ⟨code,d.1,d.2⟩

def Good (a h u T j Q : ℕ) (d : Draw P B I L A) : Prop :=
  Frequent d.1 a h ∧ Sparse d.1 j Q h ∧ ListBound d.2 (u * Fintype.card L) T

theorem three_bounds {X Y : Type} [Fintype X] [Fintype Y]
    (f g : Finset X) (q : Finset Y) (S : Finset (X × Y))
    (h₁ : 36*f.card ≤ Fintype.card X) (h₂ : 36*g.card ≤ Fintype.card X)
    (h₃ : 36*q.card ≤ Fintype.card Y)
    (sub : ∀ z ∈ S, z.1 ∈ f ∨ z.1 ∈ g ∨ z.2 ∈ q) :
    12*S.card ≤ Fintype.card (X × Y) := by
  have cover : S ⊆ (f ∪ g) ×ˢ univ ∪ univ ×ˢ q := by
    intro z hz
    rcases sub z hz with a | b | c
    · exact mem_union_left _ (mem_product.mpr ⟨mem_union_left _ a,mem_univ _⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_union_right _ b,mem_univ _⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,c⟩)
  have upper := (card_le_card cover).trans (card_union_le _ _)
  rw [card_product, card_product, card_univ, card_univ] at upper
  rw [Fintype.card_prod]
  linarith only [upper, Nat.mul_le_mul_right (Fintype.card Y) (card_union_le f g), Nat.mul_le_mul_right (Fintype.card Y) h₁, Nat.mul_le_mul_right (Fintype.card Y) h₂, Nat.mul_le_mul_left (Fintype.card X) h₃]

/-- Integrate all three failure events in one count on the full sampler. -/
theorem good_probability {a h u T j Q p : ℕ}
    (hu : 0 < u) (hj : 0 < j) (even : Fintype.card L = 2*p)
    (size : Fintype.card B * Fintype.card I = 8*a*h)
    (freq : 36*2^(Fintype.card P) ≤ 2^(2*h))
    (color : ColorCost (Fintype.card P) (Fintype.card B)
      (Fintype.card B * Fintype.card I) j Q h)
    (table : TableCost (Fintype.card A) (2^Fintype.card I) (Fintype.card L) u T p) :
    12 * (univ.filter fun d : Draw P B I L A => ¬ Good a h u T j Q d).card ≤
      Fintype.card (Draw P B I L A) := by
  have first := frequent_count (B := B) (I := I) (P := P) size freq
  have second := sparse_count (B := B) (I := I) (P := P) hj color
  have third := list_count (L := L) (A := A) (I := I) hu even table
  refine three_bounds _ _ _ _ first second third ?_
  intro d hd
  by_contra! none
  apply (mem_filter.mp hd).2
  simpa [Good] using none

/-- Numerical tests for the sampler. These involve only the sizes,
independent of the supplied formula, learner and random choices. -/
structure Samples (N g H len q a h u T j Q p : ℕ) : Prop where
  pos : 0 < u
  colors : 0 < j
  half : len = 2*p
  size : g * H = 8*a*h
  freq : 36*2^N ≤ 2^(2*h)
  color : ColorCost N g (g*H) j Q h
  table : TableCost q (2^H) len u T p

/-- A collection of finite margins used in the deterministic step. -/
structure Paths (N H len a h u T j Q e K t z l : ℕ) : Prop where
  room : 2^T ≤ Q
  pb : 0 < u*len
  cap : K*H ≤ h*(u*len)
  limit : N*a^t < (a+1)^t
  margin : 2*N < (e+1)*a
  blockRoom : (j+1)^3*(3*(l*t)) ≤ z
  clauseRoom : (j+1)^3 ≤ z

variable {a h u T j Q p e K t z l : ℕ}

omit [Fintype A] [Nonempty A] in
theorem links (code : (V → Bit) → P → Bit) (d : Draw P B I L A)
    (good : Good a h u T j Q d) (hj : 0 < j)
    (paths : Paths (Fintype.card P) (Fintype.card I) (Fintype.card L) a h u T j Q e K t z l) :
    (sampled code d).Links K e t j := by
  exact (sampled code d).block_links good.1 good.2.1 good.2.2 paths.room hj paths.pb paths.cap paths.limit paths.margin

end Direct.Count
