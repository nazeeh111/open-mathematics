import Trace

namespace Tangrams.Boxes
open Upper Greedy

/-- The envelope is [lo,hi), while every target interval contains [p,e).
Coordinates are absolute positions in the two-block word. -/
structure Box where
  lo : Nat
  p : Nat
  e : Nat
  hi : Nat
  hints : Nat
deriving Repr

def Box.contains (box : Box) (s n : Nat) : Bool :=
  box.lo ≤ s && s ≤ box.p && box.e ≤ s+n && s+n ≤ box.hi

/-- Each step must rule out a mate one longer than its hint. Jumps of
zero prove that no repeatable piece can reach beyond this cursor. -/
def test (mayRepeat : Nat → Nat → Bool) (stop : Nat) : Nat → Nat → Nat → Bool
  | 0, cursor, _ => decide (cursor < stop)
  | fuel+1, cursor, hints =>
    let jump := hints % 16
    decide (cursor < stop) && !mayRepeat cursor (jump+1) &&
      (jump == 0 || test mayRepeat stop fuel (cursor+jump) (hints/16))

private theorem test_progress {mayRepeat : Nat → Nat → Bool} {stop : Nat} :
    ∀ (fuel cursor hints : Nat) (ends : List Nat),
      ends.length ≤ fuel →
      (∀ p, cursor ≤ p → p < stop → ∃ e ∈ ends, p < e) →
      (∀ p, cursor ≤ p → p < stop → ∀ h < 16, mayRepeat p (h+1) = false →
        ∃ e ∈ ends, p < e ∧ e ≤ p+h) →
      test mayRepeat stop fuel cursor hints = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro cursor hints ends budget basic _ ok
    have inside : cursor < stop := of_decide_eq_true ok
    obtain ⟨e, he, _⟩ := basic cursor (by omega) inside
    have empty : ends = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty] at he
  | succ fuel ih =>
    intro cursor hints ends budget basic progress ok
    simp only [test, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨inside, absent⟩, next⟩ := ok
    obtain ⟨e, he, eLow, eHigh⟩ := progress cursor (by omega) inside
      (hints%16) (by omega) absent
    rcases next with zero | rest
    · omega
    apply ih (cursor+hints%16) (hints/16) (ends.erase e)
      (by have := List.length_erase_of_mem he; omega) _ _ rest
    · intro p hp hp2
      obtain ⟨f, hf, hfgt⟩ := basic p (by omega) hp2
      exact ⟨f, (List.mem_erase_of_ne (by omega)).mpr hf, hfgt⟩
    · intro p hp hp2 h hu hh
      obtain ⟨f, hf, hfgt, hfhi⟩ := progress p (by omega) hp2 h hu hh
      exact ⟨f, (List.mem_erase_of_ne (by omega)).mpr hf, hfgt, hfhi⟩

/-- A rectangle certificate excludes every contained factor at once. The
oracle only has to recognize mates within the rectangle's outer envelope. -/
theorem rejects {α : Type} {word : Nat → α} {s n : Nat} {box : Box}
    {mayRepeat : Nat → Nat → Bool} (inside : box.contains s n = true)
    (detected : ∀ i k, HasMate word s n i k → k ≤ 16 → mayRepeat (s+i) k = true)
    (checked : test mayRepeat box.e 10 box.p box.hints = true) :
    ¬ PairedFactor word s n := by
  simp only [Box.contains, Bool.and_eq_true, decide_eq_true_eq] at inside
  obtain ⟨⟨⟨_, sp⟩, es⟩, _⟩ := inside
  rintro ⟨tiles, budget, cover, valid⟩
  let ends := (endpoints tiles).map (s+·)
  have count : ends.length ≤ 10 := by simp [ends, endpoints_length]; omega
  apply test_progress 10 box.p box.hints ends count _ _ checked
  · intro p hp hp2
    have sub : s + (p-s) = p := by omega
    have tops : ∀ pos span, HasMate word s n pos span → span ≤ n :=
      fun _ _ mate => Nat.le_trans (Nat.le_add_left _ _) mate.2.1
    obtain ⟨e, he, gt, _⟩ := endpoints_cover tops cover valid (p := p-s) (by omega)
    exact ⟨s+e, List.mem_map_of_mem he, by omega⟩
  · intro p hp hp2 h hsmall noMate
    have sub : s + (p-s) = p := by omega
    let bound := fun i => if i = p-s then h else n
    have tops : ∀ pos span, HasMate word s n pos span → span ≤ bound pos := by
      intro pos span mate
      by_cases here : pos = p-s
      · subst pos
        simp [bound]
        apply Classical.byContradiction
        intro gt
        have someMate := MateBounds.hasMate_shorten (by omega : 0 < h+1) (by omega) mate
        have yes := detected _ _ someMate (by omega)
        rw [sub, noMate] at yes
        contradiction
      · simp [bound, here]
        have := mate.2.1
        omega
    obtain ⟨e, he, gt, hi⟩ := endpoints_cover tops cover valid (p := p-s) (by omega)
    simp [bound] at hi
    exact ⟨s+e, List.mem_map_of_mem he, by omega, by omega⟩

#print axioms rejects
end Tangrams.Boxes
