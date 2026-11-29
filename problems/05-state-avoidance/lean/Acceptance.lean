import StateAvoidance

example : StateAvoidance.Conjecture ↔
    ∀ n m : Nat, 2 ≤ n → ∀ δ : Fin n → Fin m → Fin n,
      (∀ p r, ∃ u : List (Fin m), u.foldl δ p = r) →
      (∃ u : List (Fin m), ∃ r, ∀ p, u.foldl δ p = r) →
      ∀ q, ∃ w : List (Fin m), w.length ≤ 2 * n - 2 ∧ ∀ p, w.foldl δ p ≠ q :=
  Iff.rfl

example (n m : Nat) (hn : 2 ≤ n) (δ : Fin n → Fin m → Fin n)
    (connected : ∀ p r, ∃ u : List (Fin m), u.foldl δ p = r)
    (reset : ∃ u : List (Fin m), ∃ r, ∀ p, u.foldl δ p = r)
    (q x y : Fin n) :
    ∃ w : List (Fin m), w.length ≤ n ∧ w.foldl δ x ≠ q ∧ w.foldl δ y ≠ q :=
  StateAvoidance.avoidFromTwo hn connected reset q x y

example (n m : Nat) (hn : 2 ≤ n) (δ : Fin n → Fin m → Fin n)
    (connected : ∀ p r, ∃ u : List (Fin m), u.foldl δ p = r)
    (reset : ∃ u : List (Fin m), ∃ r, ∀ p, u.foldl δ p = r)
    (a : Fin m) (x y : Fin n) (image : ∀ p, δ p a = x ∨ δ p a = y)
    (q : Fin n) :
    ∃ w : List (Fin m), w.length ≤ 2 * n - 2 ∧ ∀ p, w.foldl δ p ≠ q :=
  StateAvoidance.rankTwoLetter hn connected reset ⟨a, x, y, image⟩ q

/-- info: 'StateAvoidance.avoidFromTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StateAvoidance.avoidFromTwo
/-- info: 'StateAvoidance.rankTwoLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StateAvoidance.rankTwoLetter
