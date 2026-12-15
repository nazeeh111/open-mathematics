import Direct

/-! The advertised finite theorem in terms of explicit trees, error
counts, and verified witnesses. This file is a consumer, not imported
by the proof. The SAT premise used for the complexity corollary is
absent here. -/

open Finset UniformBarrier Direct
open UniformBarrier.Validation
open scoped Classical

namespace CheckDirect

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1600000

/-- The exact balanced n-leaf subproblem requested of the learner.
Coins have arbitrary fixed length. Only writing-time bounds the output. -/
def Accurate {n k : ℕ} (L : (Input (Fin n) → Bool) → Fin (2^k) → UniformBarrier.Tree (Fin n)) : Prop :=
  ∀ f : Input (Fin n) → Bool, 2 * (univ.filter fun x => f x = true).card = 2^n →
    (∃ t : UniformBarrier.Tree (Fin n), t.leaves ≤ n ∧ ∀ x, t.run x = f x) →
    2 * Fintype.card (Fin (2^k)) ≤ 3 * (univ.filter fun seed =>
      n * (univ.filter fun x => ((L f seed).run x != f x) = true).card ≤ 2^n).card

def Claim (r : ℕ) : Prop :=
  ∃ m₀, ∀ m ≥ m₀, ∃ (s : Parameters) (v b : ℕ) (E : s.Vectors m),
    (∃ d : ℕ, s.n = 2^d) ∧
    Nat.log 2 s.n * Nat.log 2 m ≤ Direct.Numeric.timeFactor*m ∧
    Direct.Numeric.Sizes m s ∧
    (∀ x y i, E (x+y) i = E x i + E y i) ∧
    ∀ c ≤ (2*m)^3, ∀ cs : Fin c → Clause (Fin m),
      Nonempty (Parameters.Protocol E cs) ∧ ∀ π : Parameters.Protocol E cs,
      (∀ d, 2 * (univ.filter fun x => π.oracle d x = true).card = 2^s.n) ∧
      ((∃ x, ∀ i, Sat (cs i) x) → ∀ d, ∃ t : UniformBarrier.Tree (Fin s.n),
        t.leaves ≤ s.n ∧ ∀ x, t.run x = π.oracle d x) ∧
      (∀ d t, (trials (π.matrix d) (Pointer.recover (π.place d) t)).length = t.leaves * 2^s.j) ∧
      ∀ k : ℕ, Nonempty (s.SeedSpace v b k ≃ s.Tapes (Fin (2^k))) ∧
        ∀ e : s.SeedSpace v b k ≃ s.Tapes (Fin (2^k)),
        ∀ L : (Input (Fin s.n) → Bool) → Fin (2^k) → UniformBarrier.Tree (Fin s.n),
        (∀ z x, π.run L (e z) = some x → ∀ i, Sat (cs i) x) ∧
        (Accurate L → (∀ f seed, (L f seed).leaves ≤ s.n^(r + Nat.log 2 (Nat.log 2 s.n) / 2^28)) →
          (∃ x, ∀ i, Sat (cs i) x) →
          22 * Fintype.card (s.SeedSpace v b k) ≤
            27 * (univ.filter fun z => (π.run L (e z)).isSome = true).card)

theorem accepted (r : ℕ) : Claim r := by
  obtain ⟨m₀,all⟩ := Direct.uniform_search r
  refine ⟨m₀,?_⟩
  intro m large
  obtain ⟨s,v,b,a,E,scale,linear,_,works⟩ := all m large
  exact ⟨s,v,b,E,scale.dimension,scale.time,scale.resources,linear,works⟩

example : 3 * 22 ≥ 2 * 27 := by decide

#print axioms accepted
#print axioms Direct.uniform_search
#print axioms Direct.uniform_interactive
#print axioms Direct.Dialogue.request_bound
#print axioms Direct.Dialogue.same_history
#print axioms Direct.make_code
#print axioms Direct.Numeric.margins
#print axioms Direct.Numeric.schedule_sizes
#print axioms Direct.Numeric.fourth_power
#print axioms Direct.calibrate
#print axioms Direct.Parameters.Protocol.extract
#print axioms Direct.Parameters.Protocol.no_false_witness
#print axioms Direct.Parameters.fair_search
#print axioms Direct.Graphs.Events.finds_cover

end CheckDirect
