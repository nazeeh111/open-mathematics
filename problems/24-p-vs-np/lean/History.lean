import Std

namespace TraceHistory

/-- Embed a finite Boolean word at odd times and return false everywhere else. -/
def trace {m : Nat} (f : Fin m → Bool) (t : Nat) : Bool :=
  if t % 2 = 1 then
    if h : t / 2 < m then f ⟨t / 2, h⟩ else false
  else
    false

theorem trace_even {m : Nat} (f : Fin m → Bool) (i : Nat) :
    trace f (2 * i) = false := by
  have h : (2 * i) % 2 ≠ 1 := by omega
  simp [trace, h]

theorem trace_odd {m : Nat} (f : Fin m → Bool) (i : Fin m) :
    trace f (2 * i.val + 1) = f i := by
  have hmod : (2 * i.val + 1) % 2 = 1 := by omega
  have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
  have hi : i.val < m := i.isLt
  simp [trace, hmod, hdiv, hi]

theorem trace_outside {m : Nat} (f : Fin m → Bool) {t : Nat} (ht : 2 * m ≤ t) :
    trace f t = false := by
  have h : ¬ t / 2 < m := by omega
  simp [trace, h]

/-- The tested edges run from time zero up to the final even time 2m. -/
def adjacentConsistent {m : Nat} (f : Fin m → Bool) : Prop :=
  ∀ t, t < 2 * m → trace f t = trace f (t + 1)

theorem adjacent_consistent_iff {m : Nat} (f : Fin m → Bool) :
    adjacentConsistent f ↔ ∀ i, f i = false := by
  constructor
  · intro h i
    have hi : 2 * i.val < 2 * m := by omega
    have hedge := h (2 * i.val) hi
    rw [trace_even, trace_odd] at hedge
    exact hedge.symm
  · intro h t _
    have hall (s : Nat) : trace f s = false := by
      unfold trace
      split
      · split
        · exact h _
        · rfl
      · rfl
    rw [hall, hall]

/-- A true value gives explicit adjacent rows witnessing inconsistency. -/
theorem adjacent_witness {m : Nat} (f : Fin m → Bool) (i : Fin m) (hi : f i = true) :
    2 * i.val < 2 * m ∧ trace f (2 * i.val) ≠ trace f (2 * i.val + 1) := by
  constructor
  · omega
  · rw [trace_even, trace_odd, hi]
    decide

example : adjacentConsistent (fun _ : Fin 0 => true) := by
  rw [adjacent_consistent_iff]
  intro i
  exact Fin.elim0 i

example : ¬ adjacentConsistent (fun _ : Fin 1 => true) := by
  intro h
  exact Bool.noConfusion ((adjacent_consistent_iff _).mp h 0)

end TraceHistory

#print axioms TraceHistory.trace_odd
#print axioms TraceHistory.trace_outside
#print axioms TraceHistory.adjacent_consistent_iff
#print axioms TraceHistory.adjacent_witness
