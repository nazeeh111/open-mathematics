import WindowTable

/-!
A rule is keyed by the unmarked word.  The checker compares its proposed
interior to the actual marked interior, which also certifies sharing when
the same image occurs in unrelated fragments.
-/

namespace FormulaAvoidability.B5.Marked

structure Rule (β : Type) where
  l : Nat
  r : Nat
  core : Tape β

abbrev Book (β : Type) := List β → Rule β

variable {m : Letter → List β} {cfg : Alphabet β} {book : Book β}

def Passed (cfg : Alphabet β) (book : Book β) (w : Tape β) : Prop :=
  let row := book (erase w)
  row.l + row.r < w.length ∧
    (erase w).take row.l ∈ cfg.starts ∧
    (erase w).drop (w.length - row.r) ∈ cfg.ends ∧
    Begins w row.l ∧ Ends w row.r ∧
    inner w row.l row.r = row.core ∧
    (w.length = cfg.width → row.l ≤ cfg.leftMax ∧ row.r ≤ cfg.rightMax)

def Exempt (cfg : Alphabet β) (w : Tape β) : Prop :=
  w.length < cfg.width ∧ erase w ∈ cfg.small

variable [DecidableEq β]

instance (cfg : Alphabet β) (book : Book β) (w : Tape β) :
    Decidable (Passed cfg book w) := by
  unfold Passed Begins Ends
  infer_instance

instance (cfg : Alphabet β) (w : Tape β) : Decidable (Exempt cfg w) := by
  unfold Exempt
  infer_instance

def testPrefix (cfg : Alphabet β) (book : Book β) (w : Tape β) : Bool :=
  decide (Exempt cfg w ∨ Passed cfg book w)

def testPrefixes (cfg : Alphabet β) (book : Book β) (w : Tape β) : Bool :=
  (List.range cfg.width).all fun i => testPrefix cfg book (w.take (i + 1))

def Passes (m : Letter → List β) (cfg : Alphabet β) (book : Book β) : Prop :=
  ∀ w, Present m w → w ≠ [] → w.length ≤ cfg.width →
    Exempt cfg w ∨ Passed cfg book w

theorem passes_of_rows {d : Dictionary} (nonempty : ∀ x, m x ≠ [])
    (covers : Covers cfg.width d)
    (rows : d.all (firstStarts m cfg.width (testPrefixes cfg book)) = true) :
    Passes m cfg book := by
  intro w hw hne small
  obtain ⟨v, hp, all⟩ := test_marked nonempty covers rows hw hne small
  have pos := List.length_pos_iff.mpr hne
  have ok := List.all_eq_true.mp all (w.length - 1) (List.mem_range.mpr (by omega))
  rw [show w.length - 1 + 1 = w.length by omega, ← List.prefix_iff_eq_take.mp hp] at ok
  exact of_decide_eq_true ok

omit [DecidableEq β] in
private theorem shared_of_inner_eq {s t : Tape β} {l r : Nat}
    (len : t.length = s.length) (same : inner t l r = inner s l r)
    (i : Nat) (lo : l ≤ i) (hi : i + r < s.length) : t[i]? = s[i]? := by
  have h := congrArg (fun (u : Tape β) => u[i - l]?) same
  unfold inner at h
  simp only [len, List.getElem?_take_of_lt (by omega : i - l < s.length - r - l),
    List.getElem?_drop, Nat.add_sub_of_le lo] at h
  exact h

omit [DecidableEq β] in
private theorem passes_cuts (checked : Passes m cfg book)
    {s : Tape β} (hs : Present m s) (hne : s ≠ []) (len : s.length ≤ cfg.width)
    (test : ¬ Exempt cfg s) :
    ∃ l r, Cuts m cfg s l r ∧
      (s.length = cfg.width → l ≤ cfg.leftMax ∧ r ≤ cfg.rightMax) := by
  obtain ⟨fit, left, right, first, last, core, extent⟩ :=
    (checked _ hs hne len).resolve_left test
  refine ⟨_, _, ⟨fit, left, right, first, last, ?_⟩, extent⟩
  intro t ht he i lo hi
  have sameLen := length_eq_of_erase he
  have ne : t ≠ [] := by
    have pos := List.length_pos_iff.mpr hne
    apply List.length_pos_iff.mp
    omega
  have no : ¬ Exempt cfg t := by simpa only [Exempt, sameLen, he] using test
  have actual := (checked _ ht ne (by omega)).resolve_left no
  unfold Passed at actual
  rw [he] at actual
  exact shared_of_inner_eq sameLen (actual.2.2.2.2.2.1.trans core.symm) i lo hi

omit [DecidableEq β] in
theorem Passes.full (checked : Passes m cfg book) : FullWindow m cfg := by
  intro s hs len
  have fit := cfg.fits
  have ne : s ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨l, r, cuts, bounds⟩ := passes_cuts checked hs ne (by omega)
    (fun ex => (Nat.ne_of_lt ex.1) len)
  exact ⟨l, r, (bounds len).1, (bounds len).2, cuts⟩

omit [DecidableEq β] in
theorem Passes.small (checked : Passes m cfg book) : SmallWindow m cfg := by
  intro s hs hne len
  by_cases ex : Exempt cfg s
  · exact .inl ex.2
  obtain ⟨l, r, cuts, _⟩ := passes_cuts checked hs hne (by omega) ex
  exact .inr ⟨l, r, cuts⟩

omit [DecidableEq β] in
theorem Passes.split (checked : Passes m cfg book)
    {s : Tape β} (hs : Present m s) (hne : s ≠ []) :
    erase s ∈ cfg.small ∨ ∃ left right body, SplitImage m cfg (erase s) left right body :=
  split_image checked.full checked.small hs hne

#print axioms passes_of_rows
#print axioms Passes.split

end FormulaAvoidability.B5.Marked
