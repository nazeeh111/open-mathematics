import BitLanguage
import Tabulated

/-! Executable decoding for the binary front end. Find the first
zero, compute the number of complete clauses and check the length.
The sign at the start of each record is true for a positive literal. -/
namespace ThreeRows.Bounded.Bits
open Source

private theorem first_zero (xs : List Bool) (d : Nat)
    (stop : xs[d]? = some false)
    (pre : ∀ i, i < d → xs[i]? = some true) : xs.idxOf false = d := by
  induction xs generalizing d with
  | nil => simp at stop
  | cons x xs ih =>
    cases d with
    | zero =>
      simp at stop
      simp [stop]
    | succ d =>
      have x1 := pre 0 (by omega)
      simp at x1
      have t : xs.idxOf false = d :=
        ih d (by simpa using stop) (fun j hj => by simpa using pre (j+1) (by omega))
      simp [x1,List.idxOf_cons,t]

theorem header_width (f : Packed) : (encode f).toList.idxOf false = f.width := by
  apply first_zero
  · have b := bound f
    have h := header f f.width (Nat.le_refl _)
    rw [in_range b,if_neg (Nat.lt_irrefl _)] at h
    simpa [b] using h
  · intro i hi
    have b := Nat.lt_trans hi (bound f)
    have h := header f i (Nat.le_of_lt hi)
    rw [in_range b,if_pos hi] at h
    simpa [b] using h

/-- Re-encoding checks all fields, including the terminating zero of
the header. In particular a truncated clause cannot become a valid one. -/
def parse (w : Word) : Option Input :=
  let d := w.toList.idxOf false
  let l := (w.size/(d+1)-1)/3
  let f := decoded w d l
  if encode f = w then some f.src else none

theorem parse_encode (f : Packed) : parse (encode f) = some f.src := by
  have e : encode (decoded (encode f) f.width f.src.length) = encode f := by
    apply encode_decoded _ _ _ (size f)
    · rw [header f _ (Nat.le_refl _),if_neg (Nat.lt_irrefl _)]
    · intro i hi
      rw [header f _ (Nat.le_of_lt hi),if_pos hi]
  unfold parse
  simp only [header_width,count,e,if_true,(unambiguous e).2]

theorem parse_invalid {w : Word} (h : ¬ Shape w) : parse w = none := by
  have miss (f : Packed) : encode f ≠ w := fun e => h ((shape_iff _).mpr ⟨f,e⟩)
  simp only [parse,if_neg (miss _)]

def compileWord (w : Word) :=
  match parse w with
  | none => bad
  | some s => Tabulated.compile s

theorem compile_valid (f : Packed) : compileWord (encode f) = Source.compile f.src := by
  rw [compileWord,parse_encode]
  exact Tabulated.word_eq _

theorem compile_invalid {w : Word} (h : ¬ Shape w) : compileWord w = bad := by
  rw [compileWord,parse_invalid h]

theorem compile_correct (w : Word) : sat w ↔ accepts (compileWord w) := by
  by_cases h : Shape w
  · obtain ⟨f,rfl⟩ := (shape_iff w).mp h
    rw [compile_valid,sat_encode]
    exact compile_iff _
  · rw [compile_invalid h]
    exact iff_of_false (fun ⟨f,e,_⟩ => h ((shape_iff _).mpr ⟨f,e⟩)) bad_rejected

end ThreeRows.Bounded.Bits
