import MateBounds
import LocalCheck

namespace Tangrams.Trace
open Upper Greedy

/-- A trace packs one claimed upper bound per step in a four-bit digit.
The trace can certify rejection only if the possible-match test rules out a
mate one character longer at each visited cursor. -/
def check (possible : Nat → Nat → Bool) (length : Nat) : Nat → Nat → Nat → Bool
  | 0, cursor, _ => decide (cursor < length)
  | fuel + 1, cursor, trace =>
    let jump := trace % 16
    decide (cursor < length) && !possible cursor (jump+1) &&
      check possible length fuel (cursor+jump) (trace/16)

theorem reject {α : Type} {word : Nat → α} {start length trace : Nat}
    {possible : Nat → Nat → Bool}
    (sound : ∀ p k, HasMate word start length p k → k ≤ 16 → possible p k = true)
    (accepted : check possible length 10 0 trace = true) :
    ¬ PairedFactor word start length := by
  rintro ⟨tiles, count, cover, paired⟩
  suffices claim : ∀ (fuel cursor hints : Nat) (ends : List Nat),
      ends.length ≤ fuel →
      (∀ p, cursor ≤ p → p < length → ∀ bound : Nat → Nat,
        (∀ q k, HasMate word start length q k → k ≤ bound q) →
        ∃ e ∈ ends, p < e ∧ e ≤ p + bound p) →
      check possible length fuel cursor hints = true → False by
    apply claim 10 0 trace (endpoints tiles) (by rw [endpoints_length]; omega) _ accepted
    intro p _ hp bound tops
    exact endpoints_cover tops cover paired hp
  intro fuel
  induction fuel with
  | zero =>
    intro cursor hints ends small progress ok
    have inside : cursor < length := of_decide_eq_true ok
    obtain ⟨e, he, _⟩ := progress cursor (by omega) inside (fun _ => length)
      (fun _ _ h => Nat.le_trans (Nat.le_add_left _ _) h.2.1)
    have empty : ends = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty] at he
  | succ fuel ih =>
    intro cursor hints ends small progress ok
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    obtain ⟨⟨inside, absent⟩, rest⟩ := ok
    let jump := hints % 16
    let bound := fun p => if p = cursor then jump else length
    have tops : ∀ p k, HasMate word start length p k → k ≤ bound p := by
      intro p k hm
      by_cases same : p = cursor
      · subst p
        simp only [bound, if_true]
        apply Classical.byContradiction
        intro smaller
        have hh := sound cursor (jump + 1)
          (MateBounds.hasMate_shorten (by omega) (by omega) hm)
          (by dsimp [jump]; omega)
        simp [jump, absent] at hh
      · simp only [bound, if_neg same]
        have := hm.2.1
        omega
    obtain ⟨e, he, eLow, eHigh⟩ := progress cursor (by omega) inside bound tops
    simp [bound] at eHigh
    apply ih (cursor + jump) (hints / 16) (ends.erase e)
      (by have := List.length_erase_of_mem he; omega) _ rest
    intro p hp hplen alternate hAlt
    obtain ⟨f, hf, hfLow, hfHigh⟩ := progress p (by omega) hplen alternate hAlt
    exact ⟨f, (List.mem_erase_of_ne (by omega)).mpr hf, hfLow, hfHigh⟩

/-- Negation for a shifted local word is equivalent to working in the full
ordered join at that source phase. -/
theorem to_join {α : Type} {code : α → Nat → Nat} {a b : α} {s n : Nat}
    (h : PairedFactor (ReadWindow code a b s) 0 n) :
    PairedFactor (ReadWindow code a b 0) s n := by
  apply pairedFactor_transfer id _ h
  intro j _
  simp [ReadWindow]

#print axioms reject
end Tangrams.Trace
