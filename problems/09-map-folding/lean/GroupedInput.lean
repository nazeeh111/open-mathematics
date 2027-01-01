import LabelOrder

/-!
# Changing the input convention without changing the stack

The grouped input supplies the width. It is rejected on a length
mismatch. For height at least two the empty raw word is a fixed no
instance, so the guarded conversion is a total map on malformed data
as well. At height one every raw word folds, even the empty word.
-/
namespace MapFormats
open ThreeRows.Bounded.Bits ThreeRows.Rectangles TwoRows

def grouped (h n : Nat) (a : List Bool) : Prop :=
  0<h ∧ 0<n ∧ a.length=count h n ∧
    ∃ r, PermutationStack (groupedSheet h n a) r

/-- The array version takes one pass to materialize the input array and
    one indexed read per output position. -/
def rawArray (h n : Nat) (a : List Bool) : Word :=
  let v := a.toArray
  Array.ofFn fun k : Fin (count h n) => !(v[listIndex h n k.val]?.getD false)

theorem rawArray_eq (h n : Nat) (a : List Bool) :
    rawArray h n a=scatter h n a := by
  simp [rawArray,scatter]

variable {h n : Nat} {a : List Bool} {w : Word}

theorem width (p : 0<h) (q : 0<n) (l : w.size=count h n) :
    (w.size+h)/(2*h-1)=n := by
  rw [l,(sizes p q).2,Nat.mul_div_cancel_left _ (by omega)]

theorem physical (p : 0<h) (q : 0<n) (l : w.size=count h n) :
    paperLanguage h w ↔ ∃ r, PermutationStack (sheetAt h n (labels w)) r := by
  rw [physical_input]
  unfold atHeight
  dsimp only
  rw [width p q l,←permutation_iff]
  have t := (sizes p q).2
  exact ⟨fun a => a.2.2.2,fun t' => ⟨p,q,by omega,t'⟩⟩

theorem list_iff (p : 0<h) (q : 0<n) (l : a.length=count h n) :
    grouped h n a ↔ paperLanguage h (scatter h n a) := by
  rw [physical p q (scatter_size _ _ _),same_sheet]
  exact ⟨fun x => x.2.2.2,fun x => ⟨p,q,l,x⟩⟩

theorem raw_iff (p : 0<h) (q : 0<n) (l : w.size=count h n) :
    grouped h n (group h n w) ↔ paperLanguage h w := by
  rw [list_iff p q (group_length _ _ _),ungroup p q l]

def convert (h n : Nat) (a : List Bool) : Word :=
  if 0<h ∧ 0<n ∧ a.length=count h n then rawArray h n a else #[]

private theorem empty (r : 2≤h) : ¬paperLanguage h #[] := by
  rw [physical_input]
  unfold atHeight
  simp only [Array.size_empty,Nat.zero_add]
  rw [Nat.div_eq_of_lt (by omega : h<2*h-1)]
  simp

theorem convert_iff (r : 2≤h) (n : Nat) (a : List Bool) :
    paperLanguage h (convert h n a) ↔ grouped h n a := by
  rw [convert]
  split
  next ok =>
    rw [rawArray_eq,list_iff ok.1 ok.2.1 ok.2.2]
  next bad =>
    exact iff_of_false (empty r) (fun x => bad ⟨x.1,x.2.1,x.2.2.1⟩)

/-- Recover the width before regrouping. Use zero width as an invalid
    record. No list is generated until the width test succeeds. -/
def record (h : Nat) (w : Word) : Nat × List Bool :=
  let n := (w.size+h)/(2*h-1)
  if 0<h ∧ 0<n ∧ w.size=count h n then (n,group h n w) else (0,[])

theorem record_iff (h : Nat) (w : Word) :
    grouped h (record h w).1 (record h w).2 ↔ paperLanguage h w := by
  rw [record]
  split
  next ok => exact raw_iff ok.1 ok.2.1 ok.2.2
  next bad =>
    apply iff_of_false (fun x => Nat.lt_irrefl 0 x.2.1)
    rw [physical_input]
    intro a
    let n := (w.size+h)/(2*h-1)
    have b : 0<n := a.2.1
    have c : w.size=(2*h-1)*n-h := a.2.2.1
    have t := (sizes a.1 b).2
    exact bad ⟨a.1,b,by change w.size=count h n;omega⟩

theorem round_trip (p : 0<h) (q : 0<n) (l : a.length=count h n) :
    record h (convert h n a) = (n,a) := by
  rw [convert,if_pos ⟨p,q,l⟩,rawArray_eq]
  have b := scatter_size h n a
  simp only [record,width p q b,if_pos (show 0<h ∧ 0<n ∧
    (scatter h n a).size=count h n from ⟨p,q,b⟩),regroup p q l]

theorem grouped_two (n : Nat) (a : List Bool) :
    Morgan.Chart.accepts (convert 2 n a)=true ↔ grouped 2 n a := by
  rw [finite_decision,convert_iff (Nat.le_refl 2)]

theorem grouped_three (n : Nat) (a : List Bool) :
    ThreeRows.Bounded.Tableau.physicalLanguage (convert 3 n a) ↔ grouped 3 n a := by
  rw [←height_three,←physical_input,convert_iff (by decide : 2≤3)]

#print axioms convert_iff
#print axioms record_iff
#print axioms round_trip
#print axioms grouped_two
#print axioms grouped_three
end MapFormats
