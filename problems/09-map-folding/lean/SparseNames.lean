import Decode

/-!
Arbitrary variable identifiers. Use position of first occurrence, so
the number of available names depends only on the number of clauses.
Unused indices in this numbering are harmless.
-/
namespace ThreeRows.Source
open Stamps

abbrev Clause := Vector (Nat × Bool) 3
abbrev Input := List Clause

def literal (s : Input) (j : Fin s.length) (i : Fin 3) := (s.get j).get i

def satisfiable (s : Input) :=
  ∃ v : Nat → Bool, ∀ j : Fin s.length, ∃ i : Fin 3,
    v (literal s j i).1 = (literal s j i).2

def names (s : Input) := (List.finRange s.length).flatMap fun j =>
  (List.finRange 3).map fun i => (literal s j i).1

theorem size (s : Input) : (names s).length = 3 * s.length := by
  simp [names,List.length_flatMap,List.map_const',Nat.mul_comm]

private theorem present {n} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem occurs (s : Input) (j : Fin s.length) (i : Fin 3) :
    (literal s j i).1 ∈ names s := by
  exact List.mem_flatMap.mpr ⟨j,present j,List.mem_map.mpr ⟨i,present i,rfl⟩⟩

theorem fits (s : Input) (j : Fin s.length) (i : Fin 3) :
    (names s).idxOf (literal s j i).1 < 3*s.length := by
  rw [← size s]
  exact List.idxOf_lt_length (occurs s j i)

private theorem lookup (l : List Nat) (x : Nat) (h : x ∈ l) :
    l[l.idxOf x]? = some x := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases eq : x = y
    · subst y
      simp
    · have m := (List.mem_cons.mp h).resolve_left eq
      have ne : (y == x) = false := by simp [Ne.symm eq]
      simp [List.idxOf_cons,ne,ih m]

def rename (s : Input) : Formula (3*s.length) s.length where
  name := fun j i => ⟨(names s).idxOf (literal s j i).1, fits s j i⟩
  positive := fun j i => (literal s j i).2

theorem rename_iff (s : Input) : satisfiable s ↔ Satisfiable (rename s) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun a => v (((names s)[a.val]?).getD 0),?_⟩
    intro j
    obtain ⟨i,hi⟩ := hv j
    refine ⟨i,?_⟩
    simp only [rename,lookup _ _ (occurs s j i)]
    exact hi
  · rintro ⟨v,hv⟩
    refine ⟨fun x => if h : (names s).idxOf x < 3*s.length then
        v ⟨(names s).idxOf x,h⟩ else false,?_⟩
    intro j
    obtain ⟨i,hi⟩ := hv j
    refine ⟨i,?_⟩
    dsimp only
    rw [dif_pos (fits s j i)]
    exact hi

end ThreeRows.Source
