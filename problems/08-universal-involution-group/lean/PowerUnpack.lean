import PowerWord
import PCFirst

/-!
Fast decoding of the right-hand side of an interchange. The auxiliary
lookup for the first active bit is proved in PCFirst. The result is
the very same increasing word used in the model interface.
-/
namespace UniversalInvolutionGroup.PC.Power.Batch

set_option exponentiation.threshold 512

def unpack : Nat → Nat → List Index
  | 0, _ => []
  | t+1, x =>
    if low 268 x = 0 then [] else
      let i := first x
      ⟨i % 268, Nat.mod_lt _ (by decide)⟩ :: unpack t (x ^^^ 2^i)

theorem unpack_eq (t x s : Nat) (h : Above s x) (cover : 268 ≤ s+t) :
    unpack t x = word 268 x := by
  have empty {x : Nat} (large : Above 268 x) : word 268 x = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    exact fun e => (Nat.not_le_of_lt i.isLt) (large i.val e)
  induction t generalizing x s with
  | zero => exact (empty (h.of_le (by omega))).symm
  | succ t ih =>
    rw [unpack]
    split
    next hz => exact (empty (Above.of_low_zero hz)).symm
    next hn =>
      obtain ⟨hi,eq,bit⟩ := first_spec (Nat.le_refl 268) hn
      let i : Index := ⟨first x, hi⟩
      have val : (⟨first x % 268, Nat.mod_lt _ (by decide)⟩ : Index) = i :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      have hix := h _ bit
      have e := word_split 268 (low_bound (first x+1) x) (high_above (first x+1) x)
      rw [join_parts, high, eq, show 2^(first x) = 2^i.val from rfl, word_single] at e
      dsimp only
      rw [val, ih _ (first x + 1) (unpack_above eq) (by omega)]
      exact e.symm

theorem unpack_all (x : Nat) : unpack 268 x = word 268 x :=
  unpack_eq _ _ 0 (Above.start _) (by decide)

def active (p : Nat) (l : List Index) : Factors := l.map fun i => (i,p)

variable {A : Type} (C : Coordinates table A) (k : Nat)

theorem value_active (p : Nat) (l : List Index) :
    value C k (active p l) =
      if p.testBit k then eval C.G C.g l else C.G.one := by
  induction l with
  | nil => simp [active, value, eval]
  | cons i l ih =>
    change value C k ((i,p) :: active p l) = _
    rw [value, ih]
    cases h : p.testBit k <;> simp [gen, condGen, h, eval, C.G.oneMul]

/-- Skip a row when no measurement position needs the interchange. -/
def correctionWord (i j : Index) (q : Nat) : Factors :=
  if q = 0 then [] else
    let x := table.tail j i
    if x = 0 then [] else active q (unpack 268 x)

theorem correction_eq (i j : Index) (q : Nat) :
    correctionWord i j q =
      if q = 0 then [] else active q (word 268 (table.tail j i)) := by
  by_cases h : table.tail j i = 0
  · simp [correctionWord, h, word_zero, active]
  · simp [correctionWord, h, unpack_all]

theorem correction_higher {i j : Index} {q : Nat} (lt : i < j) :
    ∀ u ∈ correctionWord i j q, i < u.1 := by
  intro u h
  rw [correction_eq] at h
  split at h
  · simp at h
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact Nat.lt_trans lt (table_graded j i lt k hk).1

theorem correction_swap (i j : Index) (q p : Nat) (lt : i < j) :
    C.G.mul (gen C k (j,p)) (gen C k (i,q)) =
      C.G.mul (gen C k (i,q)) (C.G.mul (gen C k (j,p))
        (value C k (correctionWord i j (p &&& q)))) := by
  have e : value C k (correctionWord i j (p &&& q)) =
      if (p &&& q).testBit k then repr C.G C.g (table.tail j i) else C.G.one := by
    rw [correction_eq]
    split
    next hz => simp [hz, value]
    next => exact value_active C k _ _
  rw [e, Nat.testBit_and]
  exact swapGen C j i lt _ _

#print axioms unpack_all
#print axioms correction_swap

end UniversalInvolutionGroup.PC.Power.Batch
