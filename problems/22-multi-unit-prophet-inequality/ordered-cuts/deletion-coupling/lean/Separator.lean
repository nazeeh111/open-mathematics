import Mathlib.Data.Nat.Basic

namespace Prophet58.Separator

/-- Selection count in the first t binary decisions. Decision t is the
(t+1)-st step. Only the prefixes encountered in a statement are used. -/
def count (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => count w t + if w t then 1 else 0

def cell (w : ℕ → Bool) (t : ℕ) : ℕ × ℕ :=
  (count w t, t - count w t)

private theorem count_le (w : ℕ → Bool) (t : ℕ) : count w t ≤ t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    cases h : w t <;> simp [count, h] <;> omega

private theorem time_of_cell (w : ℕ → Bool) (t : ℕ) :
    (cell w t).1 + (cell w t).2 = t := by
  have h := count_le w t
  unfold cell
  simp only
  omega

/-- Opposite sides of a separator can share a lattice vertex only at the
same time, and that vertex must belong to the separator. -/
theorem common_cell (lo mid hi : ℕ → Bool) (t u : ℕ)
    (below : count lo t ≤ count mid t) (above : count mid t ≤ count hi t)
    (meet : cell lo t = cell hi u) :
    t = u ∧ cell mid t = cell lo t := by
  have htime : t = u := by
    calc
      t = (cell lo t).1 + (cell lo t).2 := (time_of_cell lo t).symm
      _ = (cell hi u).1 + (cell hi u).2 := by rw [meet]
      _ = u := time_of_cell hi u
  subst u
  have eq : count lo t = count hi t := congrArg Prod.fst meet
  have hm : count mid t = count lo t := by omega
  exact ⟨rfl, by simp [cell, hm]⟩

/-- At a separator vertex entered by selection, a path arriving from the
side with fewer past selections must also enter by selection. -/
theorem lower_enters_by_selection (lo mid : ℕ → Bool) (t : ℕ)
    (below : count lo t ≤ count mid t)
    (meet : cell lo (t+1) = cell mid (t+1)) (step : mid t = true) :
    lo t = true := by
  have h : count lo (t+1) = count mid (t+1) := congrArg Prod.fst meet
  cases hl : lo t with
  | true => rfl
  | false => simp [count, hl, step] at h; omega

/-- At a separator vertex entered by rejection, a path arriving from the
side with more past selections must also enter by rejection. -/
theorem upper_enters_by_rejection (mid hi : ℕ → Bool) (t : ℕ)
    (above : count mid t ≤ count hi t)
    (meet : cell hi (t+1) = cell mid (t+1)) (step : mid t = false) :
    hi t = false := by
  have h : count hi (t+1) = count mid (t+1) := congrArg Prod.fst meet
  cases hh : hi t with
  | false => rfl
  | true => simp [count, hh, step] at h; omega

#print axioms common_cell
#print axioms lower_enters_by_selection
#print axioms upper_enters_by_rejection

end Prophet58.Separator
