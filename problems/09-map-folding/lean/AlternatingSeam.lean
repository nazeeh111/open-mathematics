import Std

namespace MapFolding.AlternatingSeam

structure Edge (Cell Side : Type) where
  low : Cell
  high : Cell
  side : Side

def Alternates (rank : Cell → Int) (e f : Edge Cell Side) : Prop :=
  (rank e.low < rank f.low ∧ rank f.low < rank e.high ∧ rank e.high < rank f.high) ∨
    (rank f.low < rank e.low ∧ rank e.low < rank f.high ∧ rank f.high < rank e.high)

def Valid (edges : Edge Cell Side → Prop) (rank : Cell → Int) : Prop :=
  (∀ ⦃x y⦄, rank x = rank y → x = y) ∧
  (∀ e, edges e → rank e.low < rank e.high) ∧
  (∀ e f, edges e → edges f → e.side = f.side → ¬ Alternates rank e f)

abbrev Old (Col : Type) := Col ⊕ Col
abbrev Full (Col : Type) := Col ⊕ Old Col

def keep (e : Edge (Old Col) Side) : Edge (Full Col) Side :=
  ⟨.inr e.low, .inr e.high, e.side⟩

def copy (a b : Col) (side : Side) : Edge (Full Col) Side :=
  ⟨.inl a, .inl b, side⟩

def rung (a : Col) (side : Side) : Edge (Full Col) Side :=
  ⟨.inr (.inl a), .inl a, side⟩

/-- Old rows are B and C. The new row A copies longitudinal B creases,
reversing their required directions and keeping their sides. -/
inductive Extended (edges : Edge (Old Col) Side → Prop) (seam : Side) :
    Edge (Full Col) Side → Prop where
  | old {e} : edges e → Extended edges seam (keep e)
  | reversed {a b side} : edges ⟨.inl b, .inl a, side⟩ →
      Extended edges seam (copy a b side)
  | appended (a : Col) : Extended edges seam (rung a seam)

/-- Preserve the old rank order, then append A in the reverse order of B. -/
def appendRank (rank : Old Col → Int) (bound : Int) : Full Col → Int
  | .inl a => 2 * bound - rank (.inl a)
  | .inr a => rank a

/-- Appending the reversed row preserves valid stacks whenever the new
row-to-row rungs use a side unused by the old rows. No contiguity of the
old B ranks among the B/C ranks is required. -/
theorem append_valid (edges : Edge (Old Col) Side → Prop) (rank : Old Col → Int)
    (bound : Int) (seam : Side) (fits : ∀ x, rank x < bound)
    (unused : ∀ e, edges e → e.side ≠ seam) (valid : Valid edges rank) :
    Valid (Extended edges seam) (appendRank rank bound) := by
  obtain ⟨injective, directed, separated⟩ := valid
  refine ⟨?_, ?_, ?_⟩
  · intro x y equal
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        congr
        apply Sum.inl.inj
        apply injective
        simp only [appendRank] at equal
        omega
      | inr b =>
        have ha := fits (.inl a)
        have hb := fits b
        simp only [appendRank] at equal
        omega
    | inr a =>
      cases y with
      | inl b =>
        have ha := fits a
        have hb := fits (.inl b)
        simp only [appendRank] at equal
        omega
      | inr b => exact congrArg Sum.inr (injective equal)
  · intro e membership
    cases membership with
    | old present => exact directed _ present
    | @reversed a b side present =>
      have inequality : rank (.inl b) < rank (.inl a) := directed _ present
      simp only [copy, appendRank]
      omega
    | appended a =>
      have first := fits (.inl a)
      simp only [rung, appendRank]
      omega
  · intro e f inE inF same
    cases inE with
    | @old e presentE =>
      cases inF with
      | @old f presentF => exact separated e f presentE presentF same
      | @reversed a b side presentF =>
        have belowLow := fits e.low
        have belowHigh := fits e.high
        have aboveLow := fits (.inl a)
        have aboveHigh := fits (.inl b)
        simp only [Alternates, keep, copy, appendRank]
        omega
      | appended a => exact False.elim (unused e presentE same)
    | @reversed a b side presentE =>
      cases inF with
      | @old f presentF =>
        have belowLow := fits f.low
        have belowHigh := fits f.high
        have aboveLow := fits (.inl a)
        have aboveHigh := fits (.inl b)
        simp only [Alternates, keep, copy, appendRank]
        omega
      | @reversed c d side' presentF =>
        have noCross := separated _ _ presentE presentF same
        simp only [Alternates] at noCross
        simp only [Alternates, copy, appendRank]
        omega
      | appended c => exact False.elim (unused _ presentE same)
    | appended a =>
      cases inF with
      | @old f presentF => exact False.elim (unused f presentF same.symm)
      | @reversed c d side presentF => exact False.elim (unused _ presentF same.symm)
      | appended b =>
        simp only [Alternates, rung, appendRank]
        omega

/-- Restriction recovers the old noncrossing stack property. -/
theorem restrict_valid (edges : Edge (Old Col) Side → Prop) (rank : Full Col → Int)
    (seam : Side) (valid : Valid (Extended edges seam) rank) :
    Valid edges (fun x => rank (.inr x)) := by
  obtain ⟨injective, directed, separated⟩ := valid
  refine ⟨fun {_ _} eq => Sum.inr.inj (injective eq), ?_, ?_⟩
  · intro e present
    exact directed (keep e) (.old present)
  · intro e f presentE presentF same
    exact separated (keep e) (keep f) (.old presentE) (.old presentF) same

end MapFolding.AlternatingSeam
