import Std

namespace CapLeg

/-- Traverse the first row out to the tip, then the second row back to the root. -/
def visit {n : Nat} (i : Fin (n+n)) : Bool × Fin n :=
  if h : i.val < n then (false, ⟨i.val, h⟩)
  else (true, ⟨n+n-1-i.val, by have := i.isLt; omega⟩)

/-- Either the columns are neighbors on one row, or the step crosses a rung. -/
def adjacent {n : Nat} (u v : Bool × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val+1 = v.2.val ∨ v.2.val+1 = u.2.val)) ∨
  (u.1 ≠ v.1 ∧ u.2 = v.2)

theorem distinct {n : Nat} {i j : Fin (n+n)} (eq : visit i = visit j) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold visit at eq
  split at eq <;> split at eq <;> simp_all [Prod.mk.injEq, Fin.mk.injEq] <;> omega

theorem covers {n : Nat} (u : Bool × Fin n) :
    ∃ i : Fin (n+n), visit i = u := by
  obtain ⟨layer, c⟩ := u
  have hc := c.isLt
  cases layer with
  | false =>
    exact ⟨⟨c.val, by omega⟩, by simp [visit, hc]⟩
  | true =>
    refine ⟨⟨n+n-1-c.val, by omega⟩, ?_⟩
    simp [visit, show ¬ n+n-1-c.val < n by omega]
    apply Fin.ext
    simp
    omega

theorem follows {n : Nat} (i j : Fin (n+n)) (next : i.val+1 = j.val) :
    adjacent (visit i) (visit j) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold visit adjacent
  split <;> split <;> simp_all [Fin.mk.injEq] <;> omega

theorem endpoints {n : Nat} (h : 0 < n) :
    visit (n := n) ⟨0, by omega⟩ = (false, ⟨0,h⟩) ∧
    visit (n := n) ⟨n+n-1, by omega⟩ = (true, ⟨0,h⟩) := by
  simp [visit, h, show ¬ n+n-1 < n by omega]

#print axioms distinct
#print axioms covers
#print axioms follows
#print axioms endpoints

end CapLeg
