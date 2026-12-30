import Mathlib.Logic.Equiv.Fin.Basic

/-! Indexing conventions for a contiguous bit string. Bit zero is
the most significant in its field. The second index of an array
is the offset within its record. -/
namespace PalletLoading.Central.Stream

abbrev Bits (n : ℕ) := Fin n → Bool

variable {r s : ℕ}

def field (v : BitVec r) : Bits r := fun i => v.getMsbD i.val

def value (f : Bits r) : BitVec r :=
  (BitVec.ofBoolListBE (List.ofFn f)).cast (by simp)

theorem value_bit (f : Bits r) (i : Fin r) :
    (value f).getMsbD i.val = f i := by
  simp [value,List.getD,i.isLt]

theorem value_field (v : BitVec r) : value (field v)=v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact value_bit (field v) ⟨i,hi⟩

theorem field_value (f : Bits r) : field (value f)=f :=
  funext (value_bit f)

def glue (x : Bits r) (y : Bits s) : Bits (r+s) :=
  fun i => Sum.elim x y (finSumFinEquiv.symm i)

def front (v : Bits (r+s)) : Bits r := fun i => v (i.castAdd s)
def back (v : Bits (r+s)) : Bits s := fun i => v (i.natAdd r)

theorem front_glue (x : Bits r) (y : Bits s) : front (glue x y)=x := by
  funext i
  simp [front,glue]

theorem back_glue (x : Bits r) (y : Bits s) : back (glue x y)=y := by
  funext i
  simp [back,glue]

theorem glue_parts (f : Bits (r+s)) : glue (front f) (back f)=f := by
  funext i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a <;> simp [glue,front,back]

def flatten (v : Fin r → Bits s) : Bits (r*s) :=
  fun i => Function.uncurry v (finProdFinEquiv.symm i)

def row (v : Bits (r*s)) (i : Fin r) : Bits s :=
  fun j => v (finProdFinEquiv (i,j))

theorem row_flatten (v : Fin r → Bits s) (i : Fin r) :
    row (flatten v) i=v i := by
  funext j
  unfold row flatten
  rw [Equiv.symm_apply_apply]
  rfl

theorem flatten_row (v : Bits (r*s)) : flatten (row v)=v := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  unfold flatten
  rw [Equiv.symm_apply_apply]
  rfl

#print axioms value_bit
#print axioms value_field
#print axioms glue_parts
#print axioms row_flatten
#print axioms flatten_row
end PalletLoading.Central.Stream
