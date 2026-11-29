import Lean

namespace ExtremalPersistence

/-- The additive laws used by signed unit-pivot elimination. Every field
satisfies them with its ordinary arithmetic. -/
structure AdditiveLaws (K : Type) [Zero K] [Add K] [Sub K] : Prop where
  add_zero : ∀ a : K, a + 0 = a
  sub_zero : ∀ a : K, a - 0 = a
  add_sub_cancel : ∀ a b : K, a + b - b = a
  sub_add_cancel : ∀ a b : K, a - b + b = a

section
variable {ι K : Type} [DecidableEq ι] [Zero K] [Add K] [Sub K]

def addRow (target source : ι) (rows : ι → K) (i : ι) : K :=
  if i = target then rows i + rows source else rows i

def subRow (target source : ι) (rows : ι → K) (i : ι) : K :=
  if i = target then rows i - rows source else rows i

theorem subRow_addRow (laws : AdditiveLaws K) (target source : ι)
    (distinct : source ≠ target) (rows : ι → K) :
    subRow target source (addRow target source rows) = rows := by
  funext i
  by_cases hi : i = target
  · simp [subRow, addRow, hi, distinct, laws.add_sub_cancel]
  · simp [subRow, addRow, hi]

theorem addRow_subRow (laws : AdditiveLaws K) (target source : ι)
    (distinct : source ≠ target) (rows : ι → K) :
    addRow target source (subRow target source rows) = rows := by
  funext i
  by_cases hi : i = target
  · simp [subRow, addRow, hi, distinct, laws.sub_add_cancel]
  · simp [subRow, addRow, hi]

/-- Adding another row to a row of evaluated linear forms preserves the
zero system. Apply this pointwise to every assignment of the variables. -/
theorem addRow_zero_iff (laws : AdditiveLaws K) (target source : ι)
    (distinct : source ≠ target) (rows : ι → K) :
    (∀ i, addRow target source rows i = 0) ↔ ∀ i, rows i = 0 := by
  constructor
  · intro h i
    have eq : addRow target source rows = fun _ => 0 := funext h
    rw [← subRow_addRow laws target source distinct rows, eq]
    simp [subRow, laws.sub_zero]
  · intro h i
    simp [addRow, h, laws.add_zero]

theorem subRow_zero_iff (laws : AdditiveLaws K) (target source : ι)
    (distinct : source ≠ target) (rows : ι → K) :
    (∀ i, subRow target source rows i = 0) ↔ ∀ i, rows i = 0 := by
  constructor
  · intro h i
    have eq : subRow target source rows = fun _ => 0 := funext h
    rw [← addRow_subRow laws target source distinct rows, eq]
    simp [addRow, laws.add_zero]
  · intro h i
    simp [subRow, h, laws.sub_zero]

end
end ExtremalPersistence
