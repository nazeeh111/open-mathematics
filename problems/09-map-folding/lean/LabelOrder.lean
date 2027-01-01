import LabelPositions
import MapClassification

/-!
# Between a raw bit string and a list grouped by direction

One bit per internal edge in either format. In the original word
false is mountain. In the grouped list true is mountain. The width
is a separate argument of the latter interface. No stack is input.
-/
namespace MapFormats
open ThreeRows.Bounded.Bits ThreeRows.Rectangles

/-- Enumerate the output positions. Each reads exactly one input bit. -/
def group (h n : Nat) (w : Word) : List Bool :=
  List.ofFn fun k : Fin (count h n) => !(w[rawIndex h n k.val]?.getD false)

def scatter (h n : Nat) (a : List Bool) : Word :=
  Array.ofFn fun k : Fin (count h n) => !(a[listIndex h n k.val]?.getD false)

variable {h n i j k : Nat} {a : List Bool} {w : Word}

@[simp] theorem group_length (h n : Nat) (w : Word) :
    (group h n w).length = count h n := by simp [group]

@[simp] theorem scatter_size (h n : Nat) (a : List Bool) :
    (scatter h n a).size = count h n := by simp [scatter]

theorem ungroup (p : 0<h) (q : 0<n) (l : w.size=count h n) :
    scatter h n (group h n w) = w := by
  apply Array.ext
  · rw [scatter_size,l]
  intro k u v
  obtain ⟨r,t⟩ := from_raw p q (show k<count h n by omega)
  have y : listIndex h n k < (group h n w).length := by rw [group_length];exact r
  simp only [scatter,Array.getElem_ofFn,List.getElem?_eq_getElem y,
    Option.getD_some]
  simp only [group,List.getElem_ofFn,t,getElem?_pos w k v,Option.getD_some,Bool.not_not]

theorem regroup (p : 0<h) (q : 0<n) (l : a.length=count h n) :
    group h n (scatter h n a) = a := by
  apply List.ext_getElem
  · rw [group_length,l]
  intro k u v
  obtain ⟨r,t⟩ := from_list p q (show k<count h n by omega)
  have y : rawIndex h n k < (scatter h n a).size := by rw [scatter_size];exact r
  simp only [group,List.getElem_ofFn,getElem?_pos (scatter h n a) (rawIndex h n k) y,
    Option.getD_some]
  simp only [scatter,Array.getElem_ofFn,t,List.getElem?_eq_getElem v,Option.getD_some,Bool.not_not]

/-- The grouped list alone determines the same directed sheet. The
    guards make the functions agree even away from internal creases. -/
def groupedSheet (h n : Nat) (a : List Bool) : Sheet where
  height := h
  width := n
  east := fun i j => ((i+j)%2 == 0) ==
    (if i<h ∧ j<n-1 then a[vertical h n i j]?.getD false else false)
  south := fun i j => ((i+j)%2 == 0) ==
    (if i+1<h ∧ j<n then a[horizontal n i j]?.getD false else false)

theorem scatter_at (l : k<count h n) :
    ((labels (scatter h n a))[k]! == 0) =
      (a[listIndex h n k]?.getD false) := by
  have t : k<(labels (scatter h n a)).size := by simpa [labels] using l
  rw [getElem!_pos (labels (scatter h n a)) k t]
  simp only [labels,Array.getElem_map,scatter,Array.getElem_ofFn]
  cases (a[listIndex h n k]?.getD false) <;> rfl

theorem same_sheet (h n : Nat) (a : List Bool) :
    sheetAt h n (labels (scatter h n a)) = groupedSheet h n a := by
  unfold sheetAt groupedSheet
  congr 1
  · funext i j
    by_cases d : i<h ∧ j<n-1
    · rw [if_pos d,if_pos d]
      have z := east_pos d.1 (show j+1<n by omega)
      have e := scatter_at (a:=a) z.1
      rw [z.2.2.2] at e
      rw [←e]
      rfl
    rw [if_neg d,if_neg d]
  funext i j
  by_cases d : i+1<h ∧ j<n
  · rw [if_pos d,if_pos d]
    have z := south_pos d.1 d.2
    have e := scatter_at (a:=a) z.1
    rw [z.2.2.2] at e
    rw [←e]
    rfl
  rw [if_neg d,if_neg d]

theorem same_ranks (p : 0<h) (q : 0<n) (l : w.size=count h n) (r : Layers) :
    PermutationStack (groupedSheet h n (group h n w)) r ↔
    PermutationStack (sheetAt h n (labels w)) r := by
  rw [←same_sheet,ungroup p q l]

#print axioms ungroup
#print axioms regroup
#print axioms same_ranks
end MapFormats
