import RankThreePairs

open StateAvoidance

example {n m : Nat} (hn : 2 ≤ n) (δ : Fin n → Fin m → Fin n)
    (q x y : Fin n) (w : List (Fin m))
    (valid : w.foldl δ x ≠ q ∧ w.foldl δ y ≠ q)
    (minimal : ∀ v : List (Fin m), (v.foldl δ x ≠ q ∧ v.foldl δ y ≠ q) →
      w.length ≤ v.length)
    (length : w.length = n) {a : Fin m} (moving : δ q a ≠ q)
    {z : Fin n} (different : z ≠ q) :
    δ z a = q :=
  pairExtremalFiber hn ⟨valid, minimal⟩ length a moving z different

example {n m : Nat} (hn : 3 ≤ n) (δ : Fin n → Fin m → Fin n)
    (q x y : Fin n) (w : List (Fin m))
    (valid : w.foldl δ x ≠ q ∧ w.foldl δ y ≠ q)
    (minimal : ∀ v : List (Fin m), (v.foldl δ x ≠ q ∧ v.foldl δ y ≠ q) →
      w.length ≤ v.length)
    (length : w.length = n - 1)
    (moves : ∃ a : Fin m, δ q a ≠ q)
    (ranks : ∀ a : Fin m, ∀ u v : Fin n, ∃ s : Fin n, δ s a ≠ u ∧ δ s a ≠ v) :
    ∃ t : Fin n, t ≠ q ∧ ∀ a : Fin m, δ q a ≠ q →
      δ t a ≠ q ∧ δ t a ≠ δ q a ∧ ∀ z : Fin n, z ≠ q → z ≠ t → δ z a = q :=
  commonPairFiber hn ⟨valid, minimal⟩ length moves ranks

example {n m : Nat} (hn : 2 ≤ n) (δ : Fin n → Fin m → Fin n)
    (connected : ∀ p r, ∃ u : List (Fin m), u.foldl δ p = r)
    (reset : ∃ u : List (Fin m), ∃ r, ∀ p, u.foldl δ p = r)
    (ranks : ∀ a : Fin m, ∀ u v : Fin n, ∃ s : Fin n, δ s a ≠ u ∧ δ s a ≠ v)
    (q x y : Fin n) :
    ∃ w : List (Fin m), w.length ≤ n - 1 ∧ w.foldl δ x ≠ q ∧ w.foldl δ y ≠ q :=
  avoidFromTwoOfRankAtLeastThree hn connected reset ranks q x y

/-- info: 'StateAvoidance.pairExtremalFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairExtremalFiber
/-- info: 'StateAvoidance.commonPairFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commonPairFiber
/-- info: 'StateAvoidance.avoidFromTwoOfRankAtLeastThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoidFromTwoOfRankAtLeastThree
