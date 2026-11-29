import CubeCertificateData

namespace FormulaAvoidability.CubeCertificate

/-- Every binary word of length 50 has a constant triple or a shared occurrence. -/
theorem finite_obstruction_fifty {word : List Bool} (length : word.length = 50) :
    FiniteBad word := by
  simpa only [List.nil_append] using good_empty_fifty word length

private theorem factor_of_infix_window {word : InfiniteWord α} {start length : Nat}
    {fragment : List α}
    (contained : fragment <:+: List.ofFn (fun i : Fin length => word (start + i.val))) :
    Factor word fragment := by
  obtain ⟨offset, bound, agrees⟩ := List.isInfix_iff.mp contained
  refine ⟨start + offset, ?_⟩
  intro i
  have index : i.val + offset < length := by
    simp only [List.length_ofFn] at bound
    have := i.isLt
    omega
  have matchIndex := agrees i.val i.isLt
  rw [List.getElem?_ofFn, dif_pos index, Option.some.injEq] at matchIndex
  have addition : start + offset + i.val = start + (i.val + offset) := by omega
  simpa only [addition, List.get_eq_getElem] using matchIndex

/-- Each length-50 window witnesses a constant triple or a shared occurrence
in the infinite word. -/
theorem window_obstruction_fifty (word : InfiniteWord Bool) (start : Nat) :
    (∃ bit : Bool, Factor word [bit, bit, bit]) ∨ Occurs word := by
  let window := List.ofFn fun i : Fin 50 => word (start + i.val)
  have obstruction : FiniteBad window := finite_obstruction_fifty List.length_ofFn
  rcases obstruction with ⟨bit, triple⟩ | ⟨a, b, c, d, ha, hb, hc, hd, first, second⟩
  · exact Or.inl ⟨bit, factor_of_infix_window triple⟩
  · exact Or.inr ⟨a, b, c, d, ha, hb, hc, hd, factor_of_infix_window first,
      factor_of_infix_window second⟩

private theorem factor_map (map : α → β) {word : InfiniteWord α} {fragment : List α}
    (factor : Factor word fragment) : Factor (fun i => map (word i)) (fragment.map map) := by
  obtain ⟨start, agrees⟩ := factor
  refine ⟨start, ?_⟩
  intro i
  have index : i.val < fragment.length := by simpa using i.isLt
  simpa using congrArg map (agrees ⟨i.val, index⟩)

private def toFin (bit : Bool) : Fin 2 := if bit then 1 else 0

/-- Every constant-triple-free infinite binary word contains the formula. -/
theorem occurs_of_no_constant_triple {word : InfiniteWord (Fin 2)}
    (tripleFree : ∀ bit : Fin 2, ¬ Factor word [bit, bit, bit]) : Occurs word := by
  let bits (i : Nat) : Bool := decide (word i ≠ 0)
  have decode (i : Nat) : toFin (bits i) = word i := by
    have cases : word i = 0 ∨ word i = 1 := by omega
    rcases cases with zero | one
    · simp [bits, toFin, zero]
    · simp [bits, toFin, one]
  have mapFactor {fragment : List Bool} (factor : Factor bits fragment) :
      Factor word (fragment.map toFin) := by
    have wordEq : (fun i => toFin (bits i)) = word := funext decode
    simpa only [wordEq] using factor_map toFin factor
  rcases window_obstruction_fifty bits 0 with ⟨bit, triple⟩ |
    ⟨a, b, c, d, ha, hb, hc, hd, first, second⟩
  · exact False.elim (tripleFree (toFin bit) (by simpa using mapFactor triple))
  · refine ⟨a.map toFin, b.map toFin, c.map toFin, d.map toFin,
      by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hd, ?_, ?_⟩
    · simpa only [List.map_append] using mapFactor first
    · simpa only [List.map_append] using mapFactor second

#print axioms finite_obstruction_fifty
#print axioms occurs_of_no_constant_triple

end FormulaAvoidability.CubeCertificate
