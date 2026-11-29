import MultiCycle

open StateAvoidance

example (step : Fin n → A → Fin n)
    (connected : ∀ x y, ∃ v : List A, v.foldl step x = y)
    (r b : List (Fin n)) (nonempty : r ≠ []) (distinct : r.Nodup)
    (inside : r ⊆ b) (proper : ∃ y, y ∉ b) :
    ∃ x ∈ r, ∃ v : List A, v.foldl step x ∉ b ∧
      v.length + r.length ≤ b.length + 1 :=
  escapeBasin connected nonempty distinct inside proper

example (step : S → A → S) (a : A) (phase : S → Option (Fin m))
    (advance : ∀ s, phase (step s a) =
      (phase s).map (fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    (q : S) (i : Fin m) (target : phase q = some i)
    (u : List A) (r : List S) (image : ∀ s, u.foldl step s ∈ r)
    (rank : r.length < m) :
    ∃ v : List A, v.length ≤ u.length + (m - 1) ∧ ∀ s, v.foldl step s ≠ q :=
  avoidAfterSmallImage advance target image rank

example (step : Fin n → A → Fin n) (a : A) (phase : Fin n → Option (Fin m))
    (advance : ∀ s, phase (step s a) =
      (phase s).map (fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    (connected : ∀ x y, ∃ v : List A, v.foldl step x = y)
    (q : Fin n) (i : Fin m) (target : phase q = some i)
    (u : List A) (r b : List (Fin n)) (distinct : r.Nodup)
    (image : ∀ s, u.foldl step s ∈ r) (rank : r.length ≤ m)
    (basin : ∀ x, x ∈ b ↔ phase x ≠ none) (proper : ∃ y, y ∉ b) :
    ∃ v : List A, v.length ≤ u.length + b.length ∧ ∀ s, v.foldl step s ≠ q :=
  avoidAfterSmallImageInProperBasin connected advance target distinct image rank basin proper

example (step : Fin n → A → Fin n) (a : A) (phase : Fin n → Option (Fin m))
    (advance : ∀ s, phase (step s a) =
      (phase s).map (fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩))
    (connected : ∀ x y, ∃ v : List A, v.foldl step x = y)
    (q : Fin n) (i : Fin m) (target : phase q = some i)
    (u : List A) (r b : List (Fin n)) (distinct : r.Nodup) (basinDistinct : b.Nodup)
    (image : ∀ s, u.foldl step s ∈ r) (prefixBound : u.length ≤ n - 1)
    (rank : r.length ≤ m) (basin : ∀ x, x ∈ b ↔ phase x ≠ none)
    (proper : ∃ y, y ∉ b) :
    ∃ v : List A, v.length ≤ 2 * n - 2 ∧ ∀ s, v.foldl step s ≠ q :=
  avoidBoundInProperBasin connected advance target distinct basinDistinct
    image prefixBound rank basin proper

/-- info: 'StateAvoidance.escapeBasin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms escapeBasin
/-- info: 'StateAvoidance.avoidAfterSmallImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoidAfterSmallImage
/-- info: 'StateAvoidance.avoidAfterSmallImageInProperBasin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoidAfterSmallImageInProperBasin
/-- info: 'StateAvoidance.avoidBoundInProperBasin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms avoidBoundInProperBasin
