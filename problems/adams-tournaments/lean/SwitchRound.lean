import Std

namespace Adam.SwitchRound

-- A step is obstructed when either attachment word drops from true to false.
def blocked (a b c d : Bool) : Prop :=
  (a = true ∧ c = false) ∨ (b = true ∧ d = false)

private theorem middle {a b c d e f : Bool}
    (h : blocked a b c d) (k : blocked c d e f) : d = !c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [blocked]

private theorem alternate {a b : Nat → Bool}
    (h : ∀ i, blocked (a i) (b i) (a (i+1)) (b (i+1))) (i : Nat) :
    a (i+2) = !(a (i+1)) := by
  have p := middle (h i) (h (i+1))
  have q := middle (h (i+1)) (h (i+2))
  have s := h (i+1)
  change blocked (a (i+1)) (b (i+1)) (a (i+2)) (b (i+2)) at s
  rw [p, q] at s
  cases e : a (i+1) <;> cases f : a (i+2) <;> simp_all [blocked]

theorem uncovered {a b : Nat → Bool} (k : Nat)
    (wrap : a (2*k+2) = a 1) :
    ∃ i, ¬blocked (a i) (b i) (a (i+1)) (b (i+1)) := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ i, blocked (a i) (b i) (a (i+1)) (b (i+1)) := by
    intro i
    exact Classical.byContradiction (fun hi => hn ⟨i, hi⟩)
  have evenSteps : ∀ j, a (2*j+1) = a 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have p := alternate h (2*j)
      have q := alternate h (2*j+1)
      change a (2*j+1+2) = a 1
      simp [q, p, ih]
  have step := alternate h (2*k)
  rw [wrap, evenSteps k] at step
  cases e : a 1 <;> rw [e] at step <;> contradiction

end Adam.SwitchRound
