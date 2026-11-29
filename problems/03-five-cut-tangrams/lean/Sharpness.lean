import LocalCheck
import Parity
import Refinement

namespace Tangrams.Sharpness
open Upper

/-- A four-letter word of length 31 with no tangram factor of cut number at most five. -/
def word : List (Fin 4) :=
  [0,1,0,2,0,3,2,1,2,3,0,3,1,2,1,3,0,1,0,2,0,3,2,1,2,3,0,3,1,2,1]

private def numeric : List Nat := word.map Fin.val
private def stream (i : Nat) : Nat := numeric[i]?.getD 0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem prefix_eq : WindowList stream 0 31 = numeric := by decide +kernel

private theorem split_window (w : Nat → Nat) (start left right : Nat) :
    WindowList w start (left+right) =
      WindowList w start left ++ WindowList w (start+left) right := by
  simp [WindowList, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

private def parityCases : Bool :=
  (List.range 31).all fun start => (List.range' 1 (31-start)).all fun length =>
    Parity.evenRange (Parity.prefixMasks stream 31) start length == (length == 16)

private theorem parity_checked : parityCases = true := by decide +kernel

private theorem parity_reject {start length : Nat} (pos : 0 < length)
    (bound : start+length ≤ 31) (different : length ≠ 16) :
    ¬ PairedFactor stream start length := by
  have hstart : start ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hlength : length ∈ List.range' 1 (31-start) :=
    List.mem_range'.mpr ⟨length-1, by omega, by omega⟩
  have checked := List.all_eq_true.mp (List.all_eq_true.mp parity_checked start hstart)
    length hlength
  have expected : (length == 16) = false := by
    cases same : (length == 16)
    · rfl
    · exact False.elim (different (beq_iff_eq.mp same))
  have odd : Parity.evenRange (Parity.prefixMasks stream 31) start length = false :=
    (beq_iff_eq.mp checked).trans expected
  exact Parity.reject_of_evenRange_false bound odd

private def exactCases : Bool :=
  (List.range 16).all fun start =>
    let candidates := fastCandidates stream start 16
    (candidates.all fun tile => decide (tile.positions.length ≤ 4)) &&
      !leftSearch candidates 4 5 (List.range 16)

private theorem exact_checked : exactCases = true := by decide +kernel

private theorem length16_reject {start : Nat} (bound : start + 16 ≤ 31) :
    ¬ PairedFactor stream start 16 := by
  have checked := List.all_eq_true.mp exact_checked start (List.mem_range.mpr (by omega))
  have parts := (Bool.and_eq_true _ _).mp checked
  apply fastSearch_reject parts.1
  simpa using parts.2

theorem word_avoids : Avoids word 5 := by
  intro factor found cut
  obtain ⟨before, after, form⟩ := found
  have whole : WindowList stream 0 31 =
      before.map Fin.val ++ factor.map Fin.val ++ after.map Fin.val := by
    rw [prefix_eq]
    simpa only [numeric, List.map_append] using congrArg (List.map Fin.val) form
  have total := congrArg List.length whole
  simp only [windowList_length, List.length_append, List.length_map] at total
  have inside : before.length + factor.length ≤ 31 := by omega
  rw [total, Nat.add_assoc, split_window, split_window, Nat.zero_add] at whole
  simp only [List.append_assoc] at whole
  obtain ⟨_, middle⟩ := List.append_inj whole (by simp)
  obtain ⟨reported, _⟩ := List.append_inj middle (by simp)
  have cutWindow : CutWitness (WindowList stream before.length factor.length) 5 := by
    rw [reported]
    exact cut_map Fin.val cut
  have paired := paired_pieces_yield_paired_factor (cut_yields_paired_pieces cutWindow)
  have positive : 0 < factor.length := by
    obtain ⟨_, left, right, form, _, _, perm, equal, nonempty⟩ := cut
    have parts := perm.flatten.length_eq
    rw [form, List.flatten_append, List.length_append, ← equal] at parts
    have lp := List.length_pos_iff.mpr nonempty
    omega
  by_cases size : factor.length = 16
  · rw [size] at paired inside
    exact length16_reject inside paired
  · exact parity_reject positive inside size paired

theorem length_31_example : ∃ w : List (Fin 4), w.length = 31 ∧ Avoids w 5 :=
  ⟨word, by decide, word_avoids⟩

#print axioms length_31_example
end Tangrams.Sharpness
