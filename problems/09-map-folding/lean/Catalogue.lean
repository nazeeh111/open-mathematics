import Selection

/-!
One fixed list for each variable count. Its entries are all ordered
triples of signed names. Repetitions and tautological clauses are allowed.
-/
namespace ThreeRows.Selection
open Stamps

abbrev Signed (t : Nat) := Fin t × Bool
abbrev Triple (t : Nat) := Signed t × Signed t × Signed t

variable {t l : Nat}

def literals (t : Nat) :=
  (List.finRange t).flatMap fun i => [(i,false),(i,true)]

def catalogue (t : Nat) : List (Triple t) :=
  let a := literals t
  a.flatMap fun x => a.flatMap fun y => a.map fun z => (x,y,z)

theorem capacity (t : Nat) : (catalogue t).length = (2*t)^3 := by
  have h : (literals t).length = 2*t := by
    simp [literals,List.length_flatMap,List.map_const'] <;> omega
  simp [catalogue,List.length_flatMap,List.map_const',Function.comp_def,
    h,Nat.pow_succ,Nat.mul_assoc]

theorem listed (a : Triple t) : ∃ i, (catalogue t).get i = a := by
  have mem (s : Signed t) : s ∈ literals t := by
    exact List.mem_flatMap.mpr ⟨s.1,List.mem_ofFn.mpr ⟨s.1,rfl⟩,by
      rcases s with ⟨x,b⟩
      cases b <;> simp⟩
  apply List.mem_iff_get.mp
  exact List.mem_flatMap.mpr ⟨_,mem a.1,List.mem_flatMap.mpr
    ⟨_,mem a.2.1,List.mem_map.mpr ⟨_,mem a.2.2,rfl⟩⟩⟩

def triple (f : Formula t l) (j : Fin l) : Triple t :=
  ((f.name j 0,f.positive j 0),(f.name j 1,f.positive j 1),(f.name j 2,f.positive j 2))

def read (a : Triple t) (k : Fin 3) :=
  if k.val = 0 then a.1 else if k.val = 1 then a.2.1 else a.2.2

def universal (t : Nat) : Formula t (catalogue t).length :=
  ⟨fun j i => (read ((catalogue t).get j) i).1,fun j i => (read ((catalogue t).get j) i).2⟩

theorem lookup (t : Nat) (j : Fin (catalogue t).length) :
    triple (universal t) j = (catalogue t).get j := by rfl

def present (f : Formula t l) (i : Fin (catalogue t).length) :=
  (List.finRange l).any fun j => triple f j == (catalogue t).get i

theorem presence (f : Formula t l) (i : Fin (catalogue t).length) :
    present f i ↔ ∃ j, triple f j = (catalogue t).get i := by
  have mem (j : Fin l) : j ∈ List.finRange l := List.mem_ofFn.mpr ⟨j,rfl⟩
  simp [present,mem]

def hit (v : Fin t → Bool) (a : Signed t) := v a.1 = a.2
def trueClause (v : Fin t → Bool) (a : Triple t) := hit v a.1 ∨ hit v a.2.1 ∨ hit v a.2.2

theorem clause_iff (f : Formula t l) (j : Fin l) (v : Fin t → Bool) :
    (∃ i, v (f.name j i) = f.positive j i) ↔ trueClause v (triple f j) := three _

theorem catalogue_iff (f : Formula t l) :
    Satisfiable f ↔ Enabled (universal t) (present f) := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := (presence f i).mp hi
    rw [clause_iff,lookup,← hj]
    exact (clause_iff f j v).mp (h j)
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    intro j
    obtain ⟨i,e⟩ := listed (triple f j)
    have a := h i ((presence f i).mpr ⟨j,e.symm⟩)
    rw [clause_iff,lookup,e] at a
    exact (clause_iff f j v).mpr a

end ThreeRows.Selection
