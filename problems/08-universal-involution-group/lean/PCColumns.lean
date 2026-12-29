import PCBasis

/-!
Every descending pair whose weight is at most eleven either defines
a new letter or is assigned its own binary unknown. The finite check
verifies the inverse addresses explicitly, without a trusted ordering.
-/

namespace UniversalInvolutionGroup.PC.Certificate

def errorPair (r : Nat) : Ix × Ix :=
  (ix (pairCode r % 512), ix (pairCode r / 512))

def isDefinition (j i : Nat) : Bool :=
  let k := ix (first (correction j i))
  decide (4 ≤ k.val) && (left k).val == j && (right k).val == i

def columnTest (j i : Nat) : Bool :=
  let c := column j i
  if c = 0 then decide (11 < weight i + weight j) || isDefinition j i
  else decide (c ≤ size) && (errorPair (c-1)).1.val == j && (errorPair (c-1)).2.val == i

def rowTest (j : Nat) := allBelow (columnTest j) j

def Numbering : Prop := PassRange rowTest 0 268

theorem zero_case (checked : Numbering) {j i : Ix} (ij : i < j)
    (zero : column j.val i.val = 0) :
    11 < table.weight i + table.weight j ∨
      ∃ k : Ix, 4 ≤ k.val ∧ left k = j ∧ right k = i := by
  have q := allBelow_spec (checked j.val (Nat.zero_le _) j.isLt)
    (show i.val < j.val from ij)
  simp only [columnTest,zero,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq,
    isDefinition,Bool.and_eq_true,beq_iff_eq] at q
  rcases q with h|⟨⟨a,b⟩,c⟩
  · exact Or.inl h
  · exact Or.inr ⟨_,a,Fin.ext b,Fin.ext c⟩

theorem address_ok (checked : Numbering) {j i : Ix} (ij : i < j)
    (nonzero : column j.val i.val ≠ 0) :
    column j.val i.val - 1 < size ∧
      errorPair (column j.val i.val - 1) = (j,i) := by
  have q := allBelow_spec (checked j.val (Nat.zero_le _) j.isLt)
    (show i.val < j.val from ij)
  simp only [columnTest,nonzero,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at q
  exact ⟨by omega,Prod.ext (Fin.ext q.1.2) (Fin.ext q.2)⟩

end UniversalInvolutionGroup.PC.Certificate
