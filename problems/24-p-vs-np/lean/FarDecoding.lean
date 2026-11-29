import Std

namespace FarDecoding

variable {Index Value Hint : Type}
variable {Far : Index → Index → Prop} {Anticode : Index → Prop}

/-- Outside the anticode, every database entry is fixed at the same symbol. -/
def SupportedOn (Anticode : Index → Prop) (defaultValue : Value)
    (database : Index → Value) : Prop :=
  ∀ i, ¬ Anticode i → database i = defaultValue

/-- If the decoder only sees the hint and entries far from the target,
    the hint determines databases supported on an anticode. -/
theorem hint_injective_on_anticode
    (defaultValue : Value) (encode : (Index → Value) → Hint)
    (decode : (i : Index) → ((j : Index) → Far i j → Value) → Hint → Value)
    (hAnticode : ∀ i j, Anticode i → Anticode j → ¬ Far i j)
    (hDecode : ∀ database i, Anticode i →
      decode i (fun j _ => database j) (encode database) = database i)
    {a b : Index → Value}
    (ha : SupportedOn Anticode defaultValue a)
    (hb : SupportedOn Anticode defaultValue b)
    (hHint : encode a = encode b) : a = b := by
  funext i
  by_cases hi : Anticode i
  · have hRead : (fun j (_ : Far i j) => a j) = (fun j (_ : Far i j) => b j) := by
      funext j hFar
      have hj : ¬ Anticode j := fun hj => hAnticode i j hi hj hFar
      exact (ha j hj).trans (hb j hj).symm
    rw [← hDecode a i hi, ← hDecode b i hi, hHint, hRead]
  · exact (ha i hi).trans (hb i hi).symm

/-- A two-position instance in which the decoder may read the other position
    but only the false position can vary. A Boolean hint records that position. -/
example (a b : Bool → Bool) (ha : a true = false) (hb : b true = false)
    (hint : a false = b false) : a = b :=
  hint_injective_on_anticode (Far := fun i j => i ≠ j) (Anticode := (· = false))
    false (fun database => database false) (fun _ _ h => h)
    (by intro i j hi hj hFar; exact hFar (hi.trans hj.symm))
    (by intro database i hi; rw [hi])
    (by intro i hi; cases i <;> simp_all)
    (by intro i hi; cases i <;> simp_all)
    hint

end FarDecoding

#print axioms FarDecoding.hint_injective_on_anticode
