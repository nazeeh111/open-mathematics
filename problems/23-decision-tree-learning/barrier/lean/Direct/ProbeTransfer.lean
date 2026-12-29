import Direct.ProbeBlock
import Direct.Dialogue

/-! Reading the block assignment is the last step of a search.
The input to the search is an ordered grid graph. The learner's
queries are Boolean inputs of length n. They may be adaptive. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Probe.Grid

variable {h b n k : ℕ} {D Z : Type} [Fintype Z]

abbrev Code (h b : ℕ) := Block.Bits h b (ZMod 2)
abbrev Column (h b : ℕ) := Block.Row b (ZMod 2) → Fin h
abbrev Tape (k : ℕ) := Fin (2^k)
abbrev Query (n : ℕ) := Point n → Bool

/-- The learner's own output, before truncating failures. -/
def Learns (P : Tape k → Dialogue n) (r : ℕ) : Prop :=
  ∀ f : Query n, 2*(univ.filter fun x => f x = true).card = 2^n →
    (∃ t : Answer n, t.leaves ≤ n ∧ ∀ x, t.run x = f x) →
    2*Fintype.card (Tape k) ≤ 3*(univ.filter fun a =>
      ∃ t : Answer n, Dialogue.response f (P a) (n^r) = some t ∧
        t.leaves ≤ n^r ∧ n*(univ.filter fun x => (t.run x != f x) = true).card ≤ 2^n).card

variable (G : Graph h) (out : Column h b)

def search (r : ℕ) (oracle : D → Query n) (trials : D → Answer n → List (Code h b))
    (P : Tape k → Dialogue n) (d : D) (a : Tape k) :=
  (trials d (Dialogue.truncate P r (oracle d) a)).find? fun x =>
    decide (∀ j, Block.edgeTest G out j x)

/-- Both runs answer membership queries with the same fixed function. -/
def solve (r : ℕ) (oracle : D → Query n) (trials : D → Answer n → List (Code h b))
    (P : Tape k → Dialogue n) (z : D × Tape k × Tape k) : Option (Assignment h) :=
  Option.map (Block.read out)
    (search G out r oracle trials P z.1 z.2.1 <|> search G out r oracle trials P z.1 z.2.2)

theorem safe (x : Option (Code h b))
    (valid : ∀ y, x = some y → ∀ j, Block.edgeTest G out j y)
    (w : Assignment h) (hit : Option.map (Block.read out) x = some w) : Clique G w := by
  cases x
  ·
    simp at hit
  rename_i y
  have hw : Block.read out y = w := Option.some.inj hit
  exact hw ▸ (Block.exact_graph G out y).mp (valid _ rfl)

theorem count (run : Z → Option (Code h b)) :
    (univ.filter fun z => (Option.map (Block.read out) (run z)).isSome = true).card =
      Validation.count (fun z => (run z).isSome) := by
  simp [Validation.count]

/-- One sample space and the same exceptional draws will work for
every graph. The list guarantee concerns all accurate trees and
the search guarantee concerns two actual adaptive interactions. -/
def Guarantee [Fintype D] (n r coins : ℕ) (bad : Finset D)
    (oracle : D → Query n) (trials : D → Answer n → List (Code h b)) : Prop :=
  (∀ d, 2*(univ.filter fun x => oracle d x = true).card = 2^n) ∧
  ((∃ w, Clique G w) → ∀ d, ∃ t : Answer n,
    t.leaves ≤ n ∧ ∀ x, t.run x = oracle d x) ∧
  (∀ d t, (trials d t).length ≤ t.leaves*n) ∧
  ((∃ w, Clique G w) → ∀ d ∉ bad, ∀ t : Answer n, t.leaves ≤ n^r →
    n*(univ.filter fun x => (t.run x != oracle d x) = true).card ≤ 2^n →
    ∃ x ∈ trials d t, Clique G (Block.read out x)) ∧
  ∀ k, Nonempty (Tape (coins+k+k) ≃ D × Tape k × Tape k) ∧
  ∀ (e : Tape (coins+k+k) ≃ D × Tape k × Tape k) (P : Tape k → Dialogue n),
  (∀ z w, solve G out r oracle trials P (e z) = some w → Clique G w) ∧
  (Learns P r → (∃ w, Clique G w) →
    7*Fintype.card (Tape (coins+k+k)) ≤ 9*(univ.filter fun z =>
      (solve G out r oracle trials P (e z)).isSome = true).card)

theorem columns {h : ℕ} (pos : 0 < h) :
    ∃ out : Column h (Block.width h), Function.Surjective out := by
  exact Block.decode_exists (ZMod.card 2) pos (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le

end Direct.Probe.Grid
