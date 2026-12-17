import Direct.PairEnd

/-! An external acceptance statement. Every tape fixes an adaptive
strategy. The oracle and the list reader are selected before that
strategy. The final check uses the original predicates. -/

open Finset UniformBarrier
open scoped BigOperators Classical
noncomputable section
namespace CheckPredicates

abbrev Word (m : ℕ) := Fin m → ZMod 2
abbrev Fn (n : ℕ) := Input (Fin n) → Bool

def Works {n k : ℕ} (r : ℕ) (P : Fin (2^k) → Direct.Dialogue n) :=
  ∀ f : Fn n, 2*(univ.filter fun x => f x = true).card = 2^n →
    (∃ t : UniformBarrier.Tree (Fin n), t.leaves ≤ n ∧ ∀ x, t.run x = f x) →
    2*Fintype.card (Fin (2^k)) ≤ 3*(univ.filter fun a =>
      ∃ t : UniformBarrier.Tree (Fin n), Direct.Dialogue.response f (P a) (n^r) = some t ∧
        t.leaves ≤ n^r ∧ n*(univ.filter fun x => (t.run x != f x) = true).card ≤ 2^n).card

variable {m c n k : ℕ} {D : Type}

def search (pred : Fin c → Word m → Prop) (r : ℕ)
    (oracle : D → Fn n) (decode : D → UniformBarrier.Tree (Fin n) → List (Word m))
    (P : Fin (2^k) → Direct.Dialogue n) (d : D) (a : Fin (2^k)) :=
  (decode d (Direct.Dialogue.truncate P r (oracle d) a)).find? fun x => decide (∀ i, pred i x)

def run (pred : Fin c → Word m → Prop) (r : ℕ)
    (oracle : D → Fn n) (decode : D → UniformBarrier.Tree (Fin n) → List (Word m))
    (P : Fin (2^k) → Direct.Dialogue n) (z : D × Fin (2^k) × Fin (2^k)) :=
  search pred r oracle decode P z.1 z.2.1 <|> search pred r oracle decode P z.1 z.2.2

def Statement (m n a r : ℕ) :=
  ∃ (D : Type) (samples : Fintype D) (q : ℕ), ∀ c ≤ m^3,
    ∀ (pred : Fin c → Word m → Prop) (inputs : Fin c → Finset (Fin m)),
      (∀ i, (inputs i).card ≤ a) →
      (∀ i x y, (∀ j ∈ inputs i, x j = y j) → pred i x → pred i y) →
      ∃ (oracle : D → Fn n) (decode : D → UniformBarrier.Tree (Fin n) → List (Word m)),
      (∀ d, 2*(univ.filter fun x => oracle d x = true).card = 2^n) ∧
      ((∃ x, ∀ i, pred i x) → ∀ d, ∃ t : UniformBarrier.Tree (Fin n),
        t.leaves ≤ n ∧ ∀ x, t.run x = oracle d x) ∧
      (∀ d t, (decode d t).length ≤ t.leaves*n) ∧
      ((∃ x, ∀ i, pred i x) →
        ∃ bad : Finset D, 8*bad.card ≤ @Fintype.card D samples ∧
          ∀ d ∉ bad, ∀ t : UniformBarrier.Tree (Fin n), t.leaves ≤ n^r →
            n*(univ.filter fun x => (t.run x != oracle d x) = true).card ≤ 2^n →
            ∃ x ∈ decode d t, ∀ i, pred i x) ∧
      ∀ k, Nonempty (Fin (2^(q+k+k)) ≃ D × Fin (2^k) × Fin (2^k)) ∧
      ∀ (e : Fin (2^(q+k+k)) ≃ D × Fin (2^k) × Fin (2^k))
        (P : Fin (2^k) → Direct.Dialogue n),
      (∀ z x, run pred r oracle decode P (e z) = some x → ∀ i, pred i x) ∧
      (Works r P → (∃ x, ∀ i, pred i x) →
       7*Fintype.card (Fin (2^(q+k+k))) ≤ 9*(univ.filter fun z =>
          (run pred r oracle decode P (e z)).isSome = true).card)

open Direct.Constraints

set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1800000

theorem accepted (r : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ n a : ℕ, 0 < n ∧ m ≤ a^3 ∧
      Nat.log 2 n * Nat.log 2 m ≤ 2*Direct.Numeric.timeFactor*m ∧ Statement m n a r := by
  obtain ⟨m₀,every⟩ := Direct.Constraints.finite r
  refine ⟨m₀,?_⟩
  intro m big
  obtain ⟨s,v,b,E,cal,code,⟨π⟩,all⟩ := every m big
  have pos : 0 < s.n := (Nat.zero_le _).trans_lt (cal.all 0 (Nat.zero_le _)).precision
  have ha : m ≤ s.a^3 := by
    rw [cal.arity,← pow_mul]
    exact cal.lo
  refine ⟨s.n,s.a,pos,ha,cal.logs,s.Sample,inferInstance,s.coins b v 0,?_⟩
  intro c few pred inputs cap uses
  have fg : c ≤ s.H^128 := by
    have hp : 0 < s.H := by rw [cal.field]; positivity
    have t := Nat.pow_le_pow_left cal.lo 3
    rw [← pow_mul] at t
    exact few.trans (t.trans (Nat.pow_le_pow_right hp (by decide)))
  obtain ⟨⟨f⟩,ok⟩ := all π c fg pred inputs ⟨cap,uses⟩
  obtain ⟨balanced,small,limit,searchOK⟩ := ok f
  refine ⟨Plan.oracle f,Plan.trials π f,balanced,small,?_,?_,?_⟩
  · intro d t
    rw [limit]
    exact Nat.mul_le_mul_left _ cal.more
  · intro sat
    have bounds := cal.all c fg
    refine ⟨_,Plan.bad E bounds code,?_⟩
    intro d hd t size acc
    have good : Plan.valid (s := s) E d := by
      by_contra no
      exact hd (mem_filter.mpr ⟨mem_univ _,no⟩)
    have found := Plan.extract π f bounds (inputs := inputs) ⟨cap,uses⟩ sat d good t
      ((Nat.mul_le_mul_left 4 size).trans cal.clock) acc
    unfold Plan.investigate at found
    obtain ⟨x,mem,ok⟩ := List.find?_isSome.mp found
    exact ⟨x,mem,of_decide_eq_true ok⟩
  intro k
  obtain ⟨fair,two⟩ := searchOK k
  refine ⟨fair,?_⟩
  intro e P
  obtain ⟨safe,success⟩ := two e P
  exact ⟨safe,success⟩

#print axioms accepted
#print axioms Direct.Constraints.finite
#print axioms Direct.Constraints.Plan.adaptive
#print axioms Direct.Constraints.Plan.extract
#print axioms Direct.Constraints.candidates
#print axioms Direct.Parity.joint_witness
#print axioms Direct.Parity.predict_all
#print axioms Direct.Parity.checks

end CheckPredicates
