import Direct.PilotPay

/-! Accounting at the last new control test of a simulation. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {X : Type} [DecidableEq X] {T : Test X}
  {C K x : X → Bool} {w : X → ℕ} {P V d b : ℕ} {J : Finset X}

/-- Version of the comparison bound on prefixes with a new test left.
Only charges already made are taken, but the weight is for the entire
completed comparison path. The hypothesis is established in the text. -/
def live (T : Test X) (C : X → Bool) (w : X → ℕ) (V : ℕ) :=
  ∀ K x z, T.query K x ≠ none →
    (∀ i ∈ T.front K x, x i = z i) →
    2^(T.paid C K x) * (∏ i ∈ T.seen z, w i) ≤ V

theorem last_probe
    (ref : live T C w V) (pos : ∀ i, 1 ≤ w i)
    (next : T.query K x ≠ none) (cost : T.earns C K x J)
    (pays : P ≤ ∏ i ∈ J, w i) (log : V < 2^d*P)
    (before : b ≤ T.paid C K x) : b+1 ≤ d := by
  obtain ⟨z,agree,inc,_⟩ := cost
  have e := ref K x z next agree
  have prod : P ≤ ∏ i ∈ T.seen z, w i :=
    pays.trans (prod_le_prod_of_subset_of_one_le' inc (fun i _ _ => pos i))
  by_contra! h
  exact Nat.not_lt_of_le
    ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (show d ≤ T.paid C K x by omega)) prod).trans e) log

/-- The first inspected position of the two is set to the enabling
sign. If the second has not been inspected it can be sent the same
sign. Otherwise both have already been charged. -/
theorem first_touched {i j : X} {z : X → Bool}
    (rule : j ∈ T.front K x → i ∈ T.front K x)
    (same : ∀ k, K k = true → k ≠ j → x k = z k)
    (a : T.pivot z i) (b : T.pivot z j) :
    T.earns C K x {i,j} := by
  by_cases e : j ∈ T.front K x
  · exact Test.both (rule e) e
  rw [pair_comm]
  exact Test.unsent same e b a

end Direct.Relay
