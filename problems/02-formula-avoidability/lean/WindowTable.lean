import MarkedCuts

/-!
Only starts in the first parent block have to be tested against the
window table. Prefix extension is done before taking a cover, so the
table also covers occurrences at the right edge of a finite iterate.
-/

namespace FormulaAvoidability.B5.Marked

def allSlices (k : Nat) (ok : List α → Bool) (s : List α) : Bool :=
  (List.range (s.length + 1 - k)).all fun j => ok ((s.drop j).take k)

theorem allSlices_ok {k : Nat} {ok : List α → Bool} {s w : List α}
    (h : allSlices k ok s = true) (hw : w <:+: s) (hk : w.length = k) : ok w = true := by
  obtain ⟨p, q, rfl⟩ := hw
  have hj : p.length ∈ List.range ((p ++ w ++ q).length + 1 - k) := by
    rw [List.mem_range, List.length_append, List.length_append]
    omega
  have found := List.all_eq_true.mp h p.length hj
  simpa only [List.append_assoc, List.drop_left, ← hk, List.take_left] using found

abbrev Dictionary := List (List Letter)

def Covers (k : Nat) (d : Dictionary) : Prop :=
  ∀ w : List Letter, w.length = k → Factor presentation.limit w → w ∈ d

/-- Checking a seed and the images of the listed rows suffices. The
listed dictionary is allowed to be a superset of the true language. -/
theorem covers_of_closed {k n : Nat} {d : Dictionary} {ok : List Letter → Bool}
    (includes : ∀ w, ok w = true → w ∈ d)
    (size : k ≤ (iterate n).length) (seed : allSlices k ok (iterate n) = true)
    (steps : d.all (fun s => allSlices k ok (apply source s)) = true) : Covers k d := by
  apply source_factor_closed size (· ∈ d)
  · intro w len h
    exact includes w (allSlices_ok seed h len)
  · intro q w hq len hw
    exact includes w (allSlices_ok (List.all_eq_true.mp steps q hq) hw len)

def firstStarts (m : Letter → List β) (k : Nat) (ok : Tape β → Bool)
    (s : List Letter) : Bool :=
  match s with
  | [] => false
  | x :: v => (List.range (m x).length).all fun j => ok (((encode m (x :: v)).drop j).take k)

private theorem locate {p : Nat} {m : Letter → List β} {u : List Letter}
    (hp : p < (encode m u).length) :
    ∃ front x rest j, u = front ++ x :: rest ∧ j < (block m x).length ∧
      (encode m u).drop p = (encode m (x :: rest)).drop j := by
  induction u generalizing p with
  | nil => simp [encode] at hp
  | cons x u ih =>
    by_cases before : p < (block m x).length
    · exact ⟨[], x, u, p, rfl, before, rfl⟩
    let j := p - (block m x).length
    have eq : p = (block m x).length + j := by unfold j; omega
    change p < (block m x ++ encode m u).length at hp
    rw [List.length_append] at hp
    obtain ⟨front, y, rest, a, h, ha, hj⟩ := ih (p := j) (by omega)
    refine ⟨x :: front, y, rest, a, by rw [h]; rfl, ha, ?_⟩
    change (block m x ++ encode m u).drop p = _
    rw [eq, List.drop_append, hj]

private theorem iterate_ext (n k : Nat) : iterate n <+: iterate (n + k) := by
  induction k with
  | zero => exact List.prefix_rfl
  | succ k ih => exact ih.trans (presentation.nested (n + k))

private theorem block_len (m : Letter → List β) (x : Letter) :
    (block m x).length = (m x).length := by
  rw [← length_erase]
  exact congrArg List.length (erase_annotate x true _)

private theorem prefix_enlarge {m : Letter → List β} {w : Tape β}
    (hw : Present m w) (hne : w ≠ []) (k : Nat) :
    ∃ x rest j, Factor presentation.limit (x :: rest) ∧ k ≤ rest.length ∧
      j < (block m x).length ∧ w <+: (encode m (x :: rest)).drop j := by
  obtain ⟨n, p, q, h⟩ := hw
  have hp : p.length < (encode m (iterate n)).length := by
    rw [← h, List.length_append, List.length_append]
    have pos := List.length_pos_iff.mpr hne
    omega
  obtain ⟨front, x, tail, j, stage, hj, eq⟩ := locate hp
  have start : w <+: (encode m (x :: tail)).drop j := by
    rw [← eq, ← h, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _
  let extend := front.length + k + 1
  obtain ⟨extra, he⟩ := iterate_ext n extend
  refine ⟨x, tail ++ extra, j, presentation.factor_of_stage (n := n + extend) ?_, ?_, hj, ?_⟩
  · change x :: (tail ++ extra) <:+: iterate (n + extend)
    rw [← he, stage, List.append_assoc, List.cons_append]
    exact (List.suffix_append _ _).isInfix
  · have size : n + extend ≤ (iterate (n + extend)).length := presentation.grows _
    rw [← he, stage, List.length_append, List.length_append, List.length_cons] at size
    rw [List.length_append]
    unfold extend at size
    omega
  · have atBlock : j ≤ (encode m (x :: tail)).length := by
      change j ≤ (block m x ++ encode m tail).length
      rw [List.length_append]
      omega
    rw [← List.cons_append, encode_append, List.drop_append_of_le_length atBlock]
    exact start.trans (List.prefix_append _ _)

/-- The same offset in a length-k parent factor sees the whole window,
including the positions of actual parent cuts. -/
theorem window_cover {m : Letter → List β} {w : Tape β}
    (nonempty : ∀ x, m x ≠ []) (hw : Present m w) (hne : w ≠ [])
    {k : Nat} (bound : w.length ≤ k) :
    ∃ x tail j, (x :: tail).length = k ∧ Factor presentation.limit (x :: tail) ∧
      j < (m x).length ∧ w <+: (((encode m (x :: tail)).drop j).take k) := by
  obtain ⟨x, rest, j, factor, big, hj, start⟩ := prefix_enlarge hw hne k
  let tail := rest.take (k - 1)
  let extra := rest.drop (k - 1)
  have eq : tail ++ extra = rest := List.take_append_drop _ _
  have size : tail.length = k - 1 := by
    unfold tail
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have wk := List.length_pos_iff.mpr hne
  have long : tail.length ≤ (encode m tail).length := by
    rw [← length_erase, erase_encode]
    exact length_le_apply nonempty _
  have fit : j + k ≤ (encode m (x :: tail)).length := by
    change j + k ≤ (block m x ++ encode m tail).length
    rw [List.length_append]
    omega
  refine ⟨x, tail, j, by rw [List.length_cons]; omega, ?_, by rwa [← block_len], ?_⟩
  · obtain ⟨atStart, agrees⟩ := factor
    refine ⟨atStart, ?_⟩
    intro i
    have hp : x :: tail <+: x :: rest := ⟨extra, by rw [List.cons_append, eq]⟩
    have idx := Nat.lt_of_lt_of_le i.isLt hp.length_le
    have agree := agrees ⟨i.val, idx⟩
    change _ = (x :: rest)[i.val] at agree
    have same : (x :: rest)[i.val]? = some ((x :: tail).get i) := by
      rw [← eq, ← List.cons_append, List.getElem?_append_left i.isLt]
      exact List.getElem?_eq_getElem i.isLt
    rw [List.getElem?_eq_getElem idx, Option.some.injEq] at same
    exact agree.trans same
  · apply List.prefix_take_iff.mpr
    refine ⟨?_, bound⟩
    rw [← eq, ← List.cons_append, encode_append,
      List.drop_append_of_le_length (by omega : j ≤ (encode m (x :: tail)).length)] at start
    exact List.prefix_of_prefix_length_le start (List.prefix_append _ _)
      (by rw [List.length_drop]; omega)

theorem test_marked {m : Letter → List β} {k : Nat} {d : Dictionary}
    {ok : Tape β → Bool} (nonempty : ∀ x, m x ≠ []) (covers : Covers k d)
    (rows : d.all (firstStarts m k ok) = true)
    {w : Tape β} (hw : Present m w) (hne : w ≠ []) (size : w.length ≤ k) :
    ∃ window, w <+: window ∧ ok window = true := by
  obtain ⟨x, tail, j, len, factor, bound, h⟩ := window_cover nonempty hw hne size
  have row := List.all_eq_true.mp rows _ (covers _ len factor)
  rw [firstStarts] at row
  exact ⟨_, h, List.all_eq_true.mp row j (List.mem_range.mpr bound)⟩

#print axioms covers_of_closed
#print axioms test_marked

end FormulaAvoidability.B5.Marked
