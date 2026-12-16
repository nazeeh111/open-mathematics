import FixedSeams

/-!
In the input format with one bit indicating the presence of each
ordered triple, every emitted digit is a constant, a bit, or its negation.
-/
namespace ThreeRows.Selection
open Stamps Physical

variable {t l : Nat}

inductive Wire (l : Nat)
  | zero | one | copy (j : Fin l) | invert (j : Fin l)

def Wire.read (s : Fin l → Bool) : Wire l → Nat
  | .zero => 0
  | .one => 1
  | .copy j => (s j).toNat
  | .invert j => (!s j).toNat

def Wire.base (l : Nat) (b : Bool) : Wire l := if b then .zero else .one

theorem read_base (s : Fin l → Bool) (b : Bool) :
    Wire.read s (Wire.base l b) = digit b := by cases b <;> rfl

def AnyWire (f : (Fin l → Bool) → Bool) :=
  ∃ a : Wire l, ∀ s, digit (f s) = Wire.read s a

private theorem steady {f : (Fin l → Bool) → Bool}
    (h : ∀ s u, f s = f u) : AnyWire f := by
  refine ⟨Wire.base l (f (fun _ => false)),fun s => ?_⟩
  exact (congrArg digit (h s _)).trans (read_base s _).symm

private theorem along (f : Formula t l) (r : Fin 3) (c : Fin (width f-1)) :
    AnyWire (fun s => (grid f s).verticalMountain (r,c)) := by
  by_cases a : ∃ j, c.val = left f j
  · obtain ⟨j,h⟩ := a
    have e : c = ⟨left f j,Nat.lt_trans (pair_positions f j).1 (pair_positions f j).2.1⟩ :=
      Fin.ext h
    refine ⟨.copy j,fun s => ?_⟩
    dsimp only
    rw [e,(exchange f s j r).1]
    cases h : s j <;> simp [Wire.read,h,digit]
  by_cases b : ∃ j, c.val = right f j
  · obtain ⟨j,h⟩ := b
    have e : c = ⟨right f j,(pair_positions f j).2.1⟩ := Fin.ext h
    refine ⟨.invert j,fun s => ?_⟩
    dsimp only
    rw [e,(exchange f s j r).2]
    cases h : s j <;> simp [Wire.read,h,digit]
  apply steady
  intro s u
  by_cases eq : (grid f s).verticalMountain (r,c) = (grid f u).verticalMountain (r,c)
  · exact eq
  obtain ⟨j,_,d|d⟩ := (differences f s u r c).mp eq
  · exact False.elim (a ⟨j,d⟩)
  · exact False.elim (b ⟨j,d⟩)

private theorem across (f : Formula t l) (r c : Nat) :
    AnyWire (fun s => eastBit (grid f s) r c) := by
  by_cases h : r < 3 ∧ c < width f-1
  · simp only [eastBit,dif_pos h]
    exact along f _ _
  · apply steady
    intro s u
    simp [eastBit,h]

theorem by_row (f : Formula t l) (r off : Nat) :
    AnyWire (fun s => inRow (grid f s) r off) := by
  by_cases h : r < 2
  · by_cases k : off%2 = 0 ∧ off/2+1 < width f
    · simp only [inRow,if_pos h,if_pos k]
      exact across f _ _
    · simp only [inRow,if_pos h,if_neg k]
      apply steady
      intro s u
      simp only [southBit,seams f s u]
  · simp only [inRow,if_neg h]
    exact across f _ _

theorem label_projection (f : Formula t l) (i : Fin (5*width f-3)) :
    ∃ a : Wire l, ∀ s,
      (serialize (grid f s))[i.val]'(by rw [bit_count]; exact i.isLt) = Wire.read s a := by
  obtain ⟨a,h⟩ := by_row f (i.val / (2*width f-1)) (i.val % (2*width f-1))
  refine ⟨a,fun s => ?_⟩
  simp only [serialize,Array.getElem_ofFn]
  exact h s

/-- No variable is lost on serialization. -/
theorem injective_words (f : Formula t l) (s u : Fin l → Bool)
    (eq : serialize (grid f s) = serialize (grid f u)) : s = u := by
  have hs := congrArg (readLabels (width f)) eq
  rw [round_trip,round_trip] at hs
  funext j
  have a := (exchange f s j 0).2
  rw [hs,(exchange f u j 0).2] at a
  exact a.symm

end ThreeRows.Selection
