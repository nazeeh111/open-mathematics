import TurnSigns
import TurnSurgery

/-! Downstream acceptance types for the orbit and disk rules. -/
open TurnSigns TurnSurgery

example (B W i l p L K j : Int)
    (a : B = i + l + j) (e : B + W = 2*i + p + L - 2)
    (m : 3*(B-W) = 2*l - p + 2*K - L) :
    2*l - p = L + K - 3 - 3*j :=
  disk_count B W i l p L K j a e m

example (k : Mode) (m : Int) (a : Orbit) (l : List Orbit)
    (h : ∀ u ∈ a :: l, consistent k m u ∧
      (∀ q ∈ u.circuits, q.2.sum < q.1.sum) ∧ a.circuits.length ≤ u.circuits.length) :
    ((a :: l).map (contribution k m a.circuits.length)).sum ≠ 0 :=
  noncancellation k m a l h

example (x : Rim) (h : legal x) :
    let p := choice x
    let s := active p
    p.a = true ∧ s.c = false ∧ legal p ∧ size p = 2 ∧ size s = 4 ∧
    covered x s ∧ contained (doubles x s) p ∧ size (doubles x s) ≤ 1 ∧
    ((x.a ∧ x.d) → size x = 2 ∧ size (doubles x s) = 1) :=
  all_turns x h

private def opposite : Rim := ⟨true,false,false,true,false,false⟩

-- The unrepaired choice with both opposite cuts fails its contact bound.
example : legal opposite ∧ size (doubles opposite (active opposite)) = 2 ∧
    size (doubles opposite (active (choice opposite))) = 1 := by
  simp [opposite, legal, size, doubles, active, choice]

#print axioms TurnSigns.noncancellation
#print axioms TurnSurgery.all_turns
