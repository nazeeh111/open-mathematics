import Direct

/-! State the search and rate guarantees directly on general CNF.
This file consumes Direct. The proof does not import this file. -/

open Finset UniformBarrier UniformBarrier.Validation Direct Direct.Chain
open scoped Classical
namespace CheckLength

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 2400000

def Truth {L : ℕ} (F : Formula L) (x : Fin L → Bit) : Prop :=
  ∀ i, ∃ j, x (F.literal i j).1 = (F.literal i j).2

def Claim (r d : ℕ) : Prop :=
  ∃ L₀, ∀ L ≥ L₀,
    ∃ (s : Parameters) (v b : ℕ) (E : s.Vectors (2*L+1)),
      (∃ t : ℕ, s.n = 2^t) ∧
      Nat.log 2 s.n * Nat.log 2 L ≤ (Direct.Numeric.timeFactor * 3)*L ∧
      (∃ w : ℕ, (s.n*L)^d ≤ 2^w ∧ w^4 * (Nat.log 2 L + 1)^3 < L^4) ∧
      Direct.Numeric.Sizes (2*L+1) s ∧
      ∀ F : Formula L, (∑ i, F.width i) = L ∧ Nonempty (Numbering F) ∧
      ∀ e : Numbering F,
        (∀ x, Truth F x ↔ ∃ y, decode F e y = x ∧
          ∀ i : Fin (L+2), Sat (compiled F e i) y) ∧
        Nonempty (Parameters.Protocol E (compiled F e)) ∧
        ∀ π : Parameters.Protocol E (compiled F e), ∀ k : ℕ,
          Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
          ∀ u : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
          ∀ P : Fin (2^k) → Dialogue s.n,
            let a := r + Nat.log 2 (Nat.log 2 s.n) / 2^28
            let find := fun z => (π.run (Dialogue.truncate P a) (u z)).map (decode F e)
            (∀ z x, find z = some x → Truth F x) ∧
            (Dialogue.qualifies P a → (∃ x, Truth F x) →
              22 * Fintype.card (s.SeedSpace v b k) ≤
                27 * (univ.filter fun z => (find z).isSome = true).card)

theorem accepted (r d : ℕ) : Claim r d := by
  obtain ⟨L₀,all⟩ := Direct.uniform_cnf r d
  refine ⟨L₀,?_⟩
  intro L large
  obtain ⟨s,v,b,a,E,scale,_,_,bound,cost,works⟩ := all L large
  refine ⟨s,v,b,E,scale.dimension,bound,cost,scale.resources,?_⟩
  intro F
  exact ⟨F.length, (works F).1, fun e => ⟨fiber F e,(works F).2 e⟩⟩

/-- The same instance works for a growing range of total work bounds.
The constant C is the explicit one in the checked theorem. -/
theorem accepted_rate (r k : ℕ) :
    ∃ L₀, ∀ L ≥ L₀, ∃ (s : Parameters) (v b : ℕ) (E : s.Vectors (2*L+1)),
      let C := 8*(Direct.Numeric.timeFactor*3+1)^4 + 2^28
      let j := Nat.log 2 (Nat.log 2 s.n)
      C*k^4 ≤ j ∧
      (∀ d : ℕ, C*d^4 ≤ j → d ≤ r + j/2^28 ∧
        ∃ h : ℕ, (s.n*L)^d ≤ 2^h ∧ h^4*(Nat.log 2 L+1)^3 < L^4) ∧
      ∀ F : Formula L, Nonempty (Numbering F) ∧
        ∀ e : Numbering F, Solves E F e (r+j/2^28) v b := by
  obtain ⟨L₀,h⟩ := Direct.uniform_rate r k
  refine ⟨L₀,?_⟩
  intro L long
  obtain ⟨s,v,b,a,E,_,fit,cost,works⟩ := h L long
  exact ⟨s,v,b,E,fit,cost,works⟩

#print axioms accepted_rate
#print axioms Direct.uniform_rate
#print axioms accepted
#print axioms Direct.uniform_cnf
#print axioms Direct.Chain.fiber
#print axioms Direct.Chain.price

end CheckLength
