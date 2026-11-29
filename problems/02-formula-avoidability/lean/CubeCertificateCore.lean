import FormulaAvoidability

namespace FormulaAvoidability.CubeCertificate

def FiniteBad (word : List Bool) : Prop :=
  (∃ bit : Bool, [bit, bit, bit] <:+: word) ∨
  ∃ a b c d : List Bool, a ≠ [] ∧ b ≠ [] ∧ c ≠ [] ∧ d ≠ [] ∧
    (a ++ b ++ c ++ d ++ a ++ d ++ c) <:+: word ∧
    (c ++ d ++ a ++ d ++ c ++ b ++ a) <:+: word

def Good (bits : List Bool) (depth : Nat) : Prop :=
  ∀ suffix : List Bool, suffix.length = depth → FiniteBad (bits ++ suffix)

private def atOffset (word fragment : List Bool) (offset : Nat) : Bool :=
  fragment.isPrefixOf (word.drop offset)

private theorem offset_sound {word fragment : List Bool} {offset : Nat}
    (check : atOffset word fragment offset = true) : fragment <:+: word := by
  obtain ⟨suffix, eq⟩ := List.isPrefixOf_iff_prefix.mp check
  exact ⟨word.take offset, suffix, by rw [List.append_assoc, eq, List.take_append_drop]⟩

private def segment (bits : List Bool) (offset length : Nat) : List Bool :=
  (bits.drop offset).take length

private def checkFormula (bits : List Bool) (code : Nat) : Bool :=
  let i := code % 64
  let j := code / 64 % 64
  let aSize := code / 4096 % 64
  let bSize := code / 262144 % 64
  let cSize := code / 16777216 % 64
  let dSize := code / 1073741824 % 64
  let a := segment bits i aSize
  let b := segment bits (i + aSize) bSize
  let c := segment bits (i + aSize + bSize) cSize
  let d := segment bits (i + aSize + bSize + cSize) dSize
  !a.isEmpty && !b.isEmpty && !c.isEmpty && !d.isEmpty &&
    atOffset bits (a ++ b ++ c ++ d ++ a ++ d ++ c) i &&
    atOffset bits (c ++ d ++ a ++ d ++ c ++ b ++ a) j

private def checkLeaf (bits : List Bool) (code : Nat) : Bool :=
  if code = 1 then atOffset bits [false, false, false] (bits.length - 3)
                || atOffset bits [true, true, true] (bits.length - 3)
  else checkFormula bits (code - 2)

private theorem leaf_sound {bits : List Bool} {code : Nat}
    (checked : checkLeaf bits code = true) : FiniteBad bits := by
  unfold checkLeaf at checked
  split at checked
  · left
    rcases (by simpa only [Bool.or_eq_true] using checked :
        atOffset bits [false, false, false] (bits.length - 3) = true ∨
        atOffset bits [true, true, true] (bits.length - 3) = true) with zero | one
    · exact ⟨false, offset_sound zero⟩
    · exact ⟨true, offset_sound one⟩
  · right
    unfold checkFormula at checked
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at checked
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, first⟩, second⟩ := checked
    exact ⟨_, _, _, _, ha, hb, hc, hd, offset_sound first, offset_sound second⟩

private theorem finiteBad_append {word : List Bool} (bad : FiniteBad word)
    (suffix : List Bool) : FiniteBad (word ++ suffix) := by
  have extension := (List.prefix_append word suffix).isInfix
  rcases bad with ⟨bit, triple⟩ | ⟨a, b, c, d, ha, hb, hc, hd, first, second⟩
  · exact Or.inl ⟨bit, triple.trans extension⟩
  · exact Or.inr ⟨a, b, c, d, ha, hb, hc, hd, first.trans extension, second.trans extension⟩

theorem join {bits : List Bool} {depth : Nat} (zero : Good (bits ++ [false]) depth)
    (one : Good (bits ++ [true]) depth) : Good bits (depth + 1) := by
  intro suffix length
  cases suffix with
  | nil => simp at length
  | cons bit rest =>
    have tailLength : rest.length = depth := by simpa using length
    cases bit
    · simpa only [List.append_assoc, List.singleton_append] using zero rest tailLength
    · simpa only [List.append_assoc, List.singleton_append] using one rest tailLength

def checkTree (bits : List Bool) (depth : Nat) (codes : List Nat) : Option (List Nat) :=
  match codes with
  | [] => none
  | code :: tail =>
    if code = 0 then
      match depth with
      | 0 => none
      | n + 1 => do
        let rest ← checkTree (bits ++ [false]) n tail
        checkTree (bits ++ [true]) n rest
    else if checkLeaf bits code then some tail else none

theorem tree_sound (bits : List Bool) (depth : Nat) (codes rest : List Nat)
    (checked : checkTree bits depth codes = some rest) : Good bits depth := by
  induction depth generalizing bits codes rest with
  | zero =>
    cases codes with
    | nil => simp [checkTree] at checked
    | cons code tail =>
      by_cases branch : code = 0
      · simp [checkTree, branch] at checked
      · by_cases leaf : checkLeaf bits code = true
        · exact fun suffix _ => finiteBad_append (leaf_sound leaf) suffix
        · simp [checkTree, branch, leaf] at checked
  | succ depth ih =>
    cases codes with
    | nil => simp [checkTree] at checked
    | cons code tail =>
      by_cases branch : code = 0
      · simp only [checkTree, branch, if_true] at checked
        cases left : checkTree (bits ++ [false]) depth tail with
        | none => simp [left] at checked
        | some remaining =>
          simp [left] at checked
          exact join (ih _ _ _ left) (ih _ _ _ checked)
      · by_cases leaf : checkLeaf bits code = true
        · exact fun suffix _ => finiteBad_append (leaf_sound leaf) suffix
        · simp [checkTree, branch, leaf] at checked

theorem leaf_good (bits : List Bool) (depth code : Nat) (checked : checkTree bits depth [code] = some []) :
    Good bits depth :=
  tree_sound bits depth [code] [] checked

end FormulaAvoidability.CubeCertificate
