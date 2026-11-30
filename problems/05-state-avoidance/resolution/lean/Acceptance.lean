import Resolution

open StateAvoidance StateAvoidance.Counterexample

-- Spell out the original claim without using the definition of Conjecture.
example : ¬ (∀ n m : Nat, 2 ≤ n → ∀ δ : Fin n → Fin m → Fin n,
    (∀ p r, ∃ u : List (Fin m), u.foldl δ p = r) →
    (∃ u : List (Fin m), ∃ r, ∀ p, u.foldl δ p = r) →
    ∀ q, ∃ w : List (Fin m), w.length ≤ 2*n-2 ∧ ∀ p, w.foldl δ p ≠ q) :=
  conjectureFalse

example : ∀ p r, ∃ w : List (Fin 2), w.foldl stepFin p = r := stronglyConnectedFin
example : ∃ w : List (Fin 2), ∃ r, ∀ p, w.foldl stepFin p = r := synchronizingFin

example (w : List Letter) (h : ∀ p, w.foldl step p ≠ .q) : 43531 ≤ w.length :=
  avoidanceLowerBound w h

/-- info: 'StateAvoidance.Counterexample.conjectureFalse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StateAvoidance.Counterexample.conjectureFalse

/-- info: 'StateAvoidance.Counterexample.avoidanceLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StateAvoidance.Counterexample.avoidanceLowerBound
