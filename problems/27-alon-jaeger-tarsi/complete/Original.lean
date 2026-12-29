import WangYang
import Transport

/-!
# The matrix statements over all finite fields

`WangYang` is @yhay81's proof of Wang and Yang, without the challenge
import or wrapper. No challenge theorem is in scope. We state the goal
directly with a matrix and a single vector, then retain the two vectors
of forbidden values when descending to the prime subfield.
-/

namespace NowhereZero

/-- The requested conclusion, allowing the empty matrix. -/
theorem original (F : Type) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := AJT.theorem_ajt_all F hq n A hA
  exact ⟨x, hx, hy⟩

/-- Equivalently one can require a unit of the matrix ring. -/
theorem original_unit (F : Type) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A) :
    ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  original F hq n A (Matrix.isUnit_iff_isUnit_det A |>.mp hA)

private theorem prime_case {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det)
    (a b : Fin n → ZMod p) :
    ∃ x : Fin n → ZMod p, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) := by
  by_cases h5 : p = 5
  · subst p
    exact AJT.jX (by decide) (AJT.kv (by decide) AJT.mm) A hA a b
  · have hp7 : 7 ≤ p := by
      have h6 : p ≠ 6 := by
        intro h
        have hprime : p.Prime := Fact.out
        rw [h] at hprime
        exact absurd hprime (by decide)
      omega
    exact AJT.jX hp (AJT.kv hp (AJT.mF hp7)) A hA a b

/-- One arbitrary forbidden value at every input and output coordinate. -/
theorem affine (F : Type*) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det)
    (a b : Fin n → F) :
    ∃ x : Fin n → F, (∀ i, x i ≠ a i) ∧ (∀ i, A.mulVec x i ≠ b i) := by
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hpos : 0 < p := Nat.pos_of_ne_zero fun h => by
    have : CharP F 0 := h ▸ (inferInstance : CharP F p)
    have : CharZero F := CharP.charP_to_charZero F
    exact (Set.toFinite (Set.range (Nat.cast : ℕ → F))).not_infinite
      (Set.infinite_range_of_injective Nat.cast_injective)
  have : NeZero p := ⟨hpos.ne'⟩
  have : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let f := ZMod.castHom (dvd_refl p) F
  have hle : p ≤ Fintype.card F := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective f f.injective
  rcases hle.eq_or_lt with heq | hlt
  · have hp : 5 ≤ p := by
      have h4 : p ≠ 4 := by
        intro h
        have hprime : p.Prime := Fact.out
        rw [h] at hprime
        exact absurd hprime (by decide)
      omega
    let e : ZMod p ≃+* F := primeEquiv heq.symm
    obtain ⟨z, hz, hw⟩ := prime_case hp (A.map e.symm) (mapUnit e A hA)
      (e.symm ∘ a) (e.symm ∘ b)
    exact ⟨e ∘ z, transport e A a b z hz hw⟩
  · exact AJT.lU hpos hlt A hA a b

/-- Independent assembly of the original target through the affine theorem. -/
theorem zero_offsets (F : Type*) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) :=
  affine F hq n A hA 0 0

#print axioms original
#print axioms original_unit
#print axioms affine
#print axioms zero_offsets

end NowhereZero
