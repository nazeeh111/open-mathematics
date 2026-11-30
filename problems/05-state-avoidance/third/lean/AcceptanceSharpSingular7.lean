import SharpSingular7

open StateAvoidance

example : (List.finRange 7).map (fun s => SharpSingular7.step s 0) =
    [5, 3, 1, 2, 3, 1, 6] ∧
    (List.finRange 7).map (fun s => SharpSingular7.step s 1) =
    [0, 0, 6, 6, 6, 5, 4] := by decide

example : ∀ a : Fin 2, ∃ s t : Fin 7, s ≠ t ∧
    SharpSingular7.step s a = SharpSingular7.step t a := by
  have binary : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  intro a
  rcases binary a with rfl | rfl
  · exact ⟨1, 4, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩

example : ∀ s t : Fin 7, ∃ w : List (Fin 2), w.foldl SharpSingular7.step s = t :=
  SharpSingular7.stronglyConnected

example : ∃ w : List (Fin 2), ∃ t : Fin 7, ∀ s : Fin 7, w.foldl SharpSingular7.step s = t :=
  SharpSingular7.synchronizing

example : ∃ w : List (Fin 2), w.length = 2 * 7 - 2 ∧
    (∀ s : Fin 7, w.foldl SharpSingular7.step s ≠ 6) ∧
    ∀ v : List (Fin 2), (∀ s : Fin 7, v.foldl SharpSingular7.step s ≠ 6) → 2 * 7 - 2 ≤ v.length :=
  SharpSingular7.exactDistance

example : ∃ w : List (Fin 2), w.length = 17 ∧
    (∃ t : Fin 7, ∀ s, w.foldl SharpSingular7.step s = t) ∧
    ∀ v : List (Fin 2), (∃ t : Fin 7, ∀ s, v.foldl SharpSingular7.step s = t) → 17 ≤ v.length :=
  SharpSingular7.exactResetDistance

/-- info: 'StateAvoidance.SharpSingular7.stronglyConnected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SharpSingular7.stronglyConnected
/-- info: 'StateAvoidance.SharpSingular7.synchronizing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SharpSingular7.synchronizing
/-- info: 'StateAvoidance.SharpSingular7.exactDistance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SharpSingular7.exactDistance
/-- info: 'StateAvoidance.SharpSingular7.exactResetDistance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SharpSingular7.exactResetDistance
