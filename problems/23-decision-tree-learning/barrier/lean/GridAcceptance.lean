import Direct.ProbeGrid

/-! A check of the finite grid implication, stated separately from
the construction. A successful learner writes a tree. The agreement
fraction is measured on the entire Boolean cube. The graph is fixed
throughout, including the final tests on proposed solutions. -/

open Finset UniformBarrier Direct.Probe
open scoped Classical
noncomputable section
namespace CheckGrid

abbrev Tape (k : ℕ) := Fin (2^k)
abbrev Query (n : ℕ) := Input (Fin n) → Bool
abbrev Output (n : ℕ) := UniformBarrier.Tree (Fin n)
abbrev StringOfBits (h : ℕ) := Fin (h*(Nat.log 2 h+1)) → ZMod 2

variable {n h k : ℕ} {D : Type}

/-- Columns may repeat. Only edges in increasing row order are tested. -/
def Solves (G : Graph h) (w : Fin h → Fin h) : Prop :=
  ∀ i j, i < j → G ((i,w i),(j,w j)) = true

def Works (P : Tape k → Direct.Dialogue n) (r : ℕ) : Prop :=
  ∀ f : Query n, 2*(univ.filter fun x => f x = true).card = 2^n →
    (∃ t : Output n, t.leaves ≤ n ∧ ∀ x, t.run x = f x) →
    2*Fintype.card (Tape k) ≤ 3*(univ.filter fun a =>
      ∃ t : Output n, Direct.Dialogue.response f (P a) (n^r) = some t ∧
        t.leaves ≤ n^r ∧ n*(univ.filter fun x => (t.run x != f x) = true).card ≤ 2^n).card

def once (G : Graph h) (out : Grid.Column h (Nat.log 2 h+1)) (r : ℕ)
    (oracle : D → Query n) (trials : D → Output n → List (StringOfBits h))
    (P : Tape k → Direct.Dialogue n) (d : D) (a : Tape k) :=
  (trials d (Direct.Dialogue.truncate P r (oracle d) a)).find? fun x =>
    decide (∀ j, Block.edgeTest G out j x)

def run (G : Graph h) (out : Grid.Column h (Nat.log 2 h+1)) (r : ℕ)
    (oracle : D → Query n) (trials : D → Output n → List (StringOfBits h))
    (P : Tape k → Direct.Dialogue n) (z : D × Tape k × Tape k) :=
  Option.map (Block.read out)
    (once G out r oracle trials P z.1 z.2.1 <|> once G out r oracle trials P z.1 z.2.2)

/-- Parameters and exceptional draws are fixed before the graph.
The oracle and decoder are fixed before the learner and its coins. -/
def Statement (h n r : ℕ) : Prop :=
  ∃ (D : Type) (samples : Fintype D) (coins : ℕ) (bad : Finset D)
      (out : Grid.Column h (Nat.log 2 h+1)),
    Function.Surjective out ∧ 8*bad.card ≤ @Fintype.card D samples ∧
    ∀ G : Graph h, ∃ (oracle : D → Query n) (trials : D → Output n → List (StringOfBits h)),
    (∀ d, 2*(univ.filter fun x => oracle d x = true).card = 2^n) ∧
    ((∃ w, Solves G w) → ∀ d, ∃ t : Output n,
      t.leaves ≤ n ∧ ∀ x, t.run x = oracle d x) ∧
    (∀ d t, (trials d t).length ≤ t.leaves*n) ∧
    ((∃ w, Solves G w) → ∀ d ∉ bad, ∀ t : Output n, t.leaves ≤ n^r →
      n*(univ.filter fun x => (t.run x != oracle d x) = true).card ≤ 2^n →
      ∃ x ∈ trials d t, Solves G (Block.read out x)) ∧
    ∀ k, Nonempty (Tape (coins+k+k) ≃ D × Tape k × Tape k) ∧
    ∀ (e : Tape (coins+k+k) ≃ D × Tape k × Tape k) (P : Tape k → Direct.Dialogue n),
    (∀ z w, run G out r oracle trials P (e z) = some w → Solves G w) ∧
    (Works P r → (∃ w, Solves G w) →
      7*Fintype.card (Tape (coins+k+k)) ≤ 9*(univ.filter fun z =>
        (run G out r oracle trials P (e z)).isSome = true).card)

set_option synthInstance.maxSize 7500
set_option maxHeartbeats 2000000

theorem accepted (r : ℕ) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ n : ℕ, 0 < n ∧
      Nat.log 2 n ≤ 4*Direct.Numeric.timeFactor*h ∧ Statement h n r := by
  obtain ⟨h₀,every⟩ := Grid.assembled r
  refine ⟨max 1 h₀,?_⟩
  intro h big
  obtain ⟨s,v,b,E,_,_,pos,log,⟨π⟩,bad,few,all⟩ :=
    every h ((le_max_right _ _).trans big)
  obtain ⟨out,surj⟩ := Grid.columns (h := h) (by omega)
  refine ⟨s.n,pos,log,s.Sample,inferInstance,s.coins b v 0,bad,out,surj,few,?_⟩
  intro G
  obtain ⟨⟨f⟩,valid⟩ := all π out surj G
  refine ⟨Direct.Constraints.Plan.oracle f,Direct.Constraints.Plan.trials π f,?_⟩
  exact valid f

#print axioms accepted
#print axioms Direct.Probe.Grid.assembled


open Direct.Coding Direct.Parity Direct.Constraints

/-- In this stronger check the list is the one produced by the
decoder on every admissible layout. It cannot be replaced with a
clique chosen from the graph in advance. -/
theorem certified (r : ℕ) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ (s : Plan) (v b : ℕ) (E : Hom (h*Direct.Probe.Block.width h) s.N),
      Calibrated (h*Direct.Probe.Block.width h) r s v b ∧ Shape E s.l ∧
      0 < s.n ∧ Nat.log 2 s.n ≤ 4*Direct.Numeric.timeFactor*h ∧ Nonempty (Plan.Decoder (s := s) E) ∧
      ∃ bad : Finset s.Sample, 8*bad.card ≤ Fintype.card s.Sample ∧
      ∀ (π : Plan.Decoder (s := s) E) (out : Grid.Column h (Direct.Probe.Block.width h)),
        Function.Surjective out → ∀ G : Graph h,
          Nonempty (Plan.Layouts (s := s) E (Direct.Probe.Block.edgeTest G out)) ∧
          ∀ f : Plan.Layouts (s := s) E (Direct.Probe.Block.edgeTest G out),
            Grid.Guarantee G out s.n r (s.coins b v 0) bad (Plan.oracle f) (Plan.trials π f) := by
  exact Grid.assembled r

#print axioms certified

end CheckGrid
