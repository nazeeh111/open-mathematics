import A5

open StateAvoidance

example : (List.finRange 5).map (fun s => A5.step s 0) = [1, 0, 0, 4, 3] ∧
    (List.finRange 5).map (fun s => A5.step s 1) = [0, 2, 3, 4, 1] := by decide

example : ∀ s t : Fin 5, ∃ w : List (Fin 2), w.foldl A5.step s = t :=
  A5.stronglyConnected

example : ∃ w : List (Fin 2), ∃ t : Fin 5, ∀ s : Fin 5, w.foldl A5.step s = t :=
  A5.synchronizing

example : ∃ w : List (Fin 2), w.length = 8 ∧ (∀ s : Fin 5, w.foldl A5.step s ≠ 0) ∧
    ∀ v : List (Fin 2), (∀ s : Fin 5, v.foldl A5.step s ≠ 0) → 8 ≤ v.length :=
  A5.exactDistance

/-- info: 'StateAvoidance.A5.stronglyConnected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms A5.stronglyConnected
/-- info: 'StateAvoidance.A5.synchronizing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms A5.synchronizing
/-- info: 'StateAvoidance.A5.exactDistance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms A5.exactDistance
