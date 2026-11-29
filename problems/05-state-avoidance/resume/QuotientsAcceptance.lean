import Quotients

open StateAvoidance

example
    (primitive : ∀ n k : Nat, 2 ≤ n → ∀ step : Fin n → Fin k → Fin n,
      (∀ s t, ∃ w : List (Fin k), w.foldl step s = t) →
      (∃ w : List (Fin k), ∃ t, ∀ s, w.foldl step s = t) →
      (¬ ∃ m, 2 ≤ m ∧ m < n ∧ ∃ f : Fin n → Fin m, ∃ low : Fin m → Fin k → Fin m,
        (∀ t, ∃ s, f s = t) ∧ ∀ s a, f (step s a) = low (f s) a) →
      ∀ q, ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧ ∀ s, w.foldl step s ≠ q) :
    ∀ n k : Nat, 2 ≤ n → ∀ step : Fin n → Fin k → Fin n,
      (∀ s t, ∃ w : List (Fin k), w.foldl step s = t) →
      (∃ w : List (Fin k), ∃ t, ∀ s, w.foldl step s = t) →
      ∀ q, ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧ ∀ s, w.foldl step s ≠ q :=
  conjectureOfPrimitive primitive

example {f : S → T} {step : S → A → S} {low : T → A → T}
    (onto : ∀ t, ∃ s, f s = t) (respects : ∀ s a, f (step s a) = low (f s) a)
    (q : S) (fiber : ∀ s, f s = f q → s = q) (w : List A) :
    (∀ t, w.foldl low t ≠ f q) ↔ (∀ s, w.foldl step s ≠ q) :=
  singletonFiberAvoidance onto respects fiber w

example (step : S → A → S) (q x : S) (k : Nat) :
    (∃ w : List A, w.length ≤ k ∧ w.foldl step q ≠ q ∧ w.foldl step x ≠ q) ↔
    (∃ u : List A, ∃ a, (∀ b ∈ u, step q b = q) ∧ step q a ≠ q ∧
      step (u.foldl step x) a ≠ q ∧ u.length + 1 ≤ k) ∨
    (∃ a, step q a ≠ q ∧ 0 < k ∧
      ∃ u : List A, ∃ b, (∀ c ∈ u, step q c = q) ∧ step q b ≠ q ∧
        step (u.foldl step (step q a)) b ≠ q ∧ u.length + 1 ≤ k - 1) :=
  pairNormalForm q x k

/-- info: 'StateAvoidance.conjectureOfPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conjectureOfPrimitive
/-- info: 'StateAvoidance.singletonFiberAvoidance' does not depend on any axioms -/
#guard_msgs in
#print axioms singletonFiberAvoidance
/-- info: 'StateAvoidance.pairNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairNormalForm
