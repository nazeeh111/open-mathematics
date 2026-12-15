import Direct

/-! Separate consumer for the bounded adaptive-query theorem.
Write out the complete successful-tape event for the actual answer
before the constant fallback is used. -/

open Finset UniformBarrier Direct
open UniformBarrier.Validation
open scoped Classical

namespace CheckAdaptive

set_option synthInstance.maxSize 8000
set_option maxHeartbeats 2000000

def Meets {n k : ℕ} (P : Fin (2^k) → Dialogue n) (B : ℕ) : Prop :=
  ∀ f : Input (Fin n) → Bool,
    2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ T : UniformBarrier.Tree (Fin n), T.leaves ≤ n ∧ ∀ x, T.run x = f x) →
    2 * Fintype.card (Fin (2^k)) ≤ 3 * (univ.filter fun a =>
        ∃ T : UniformBarrier.Tree (Fin n), Dialogue.response f (P a) B = some T ∧
          T.leaves ≤ B ∧ n * (univ.filter fun x => (T.run x != f x) = true).card ≤ 2^n).card

def Claim (r : ℕ) : Prop :=
  ∃ m₀, ∀ m ≥ m₀, ∃ (s : Parameters) (v b : ℕ) (E : s.Vectors m),
    (∃ d : ℕ, s.n = 2^d) ∧
    Nat.log 2 s.n * Nat.log 2 m ≤ Direct.Numeric.timeFactor*m ∧
    Direct.Numeric.Sizes m s ∧
    ∀ c ≤ (2*m)^3, ∀ cs : Fin c → Clause (Fin m),
      Nonempty (Parameters.Protocol E cs) ∧ ∀ π : Parameters.Protocol E cs,
      ∀ k : ℕ, Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
        ∀ e : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
        ∀ P : Fin (2^k) → Dialogue s.n,
          let t := r + Nat.log 2 (Nat.log 2 s.n) / 2^28
          (∀ z x, π.run (Dialogue.truncate P t) (e z) = some x → ∀ i, Sat (cs i) x) ∧
          (Meets P (s.n^t) → (∃ x, ∀ i, Sat (cs i) x) →
           22 * Fintype.card (s.SeedSpace v b k) ≤
            27 * (univ.filter fun z =>
              (π.run (Dialogue.truncate P t) (e z)).isSome = true).card)

theorem accepted (r : ℕ) : Claim r := by
  obtain ⟨m₀,all⟩ := Direct.uniform_interactive r
  refine ⟨m₀,?_⟩
  intro m large
  obtain ⟨s,v,b,a,E,scale,_,_,works⟩ := all m large
  exact ⟨s,v,b,E,scale.dimension,scale.time,scale.resources,works⟩

#print axioms accepted

end CheckAdaptive
