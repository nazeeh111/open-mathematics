import Realizations
import MinimalOccurrence

/-!
The six initial classes exhaust normalized witnesses: one class for a
single-letter A, one for a single-letter C, and four choices of the two
bits touching the left occurrence of B when both endpoints differ.
-/

namespace FormulaAvoidability.B5.Marked

open Descent Reduction

abbrev Bit := Fin 2

def initialShort (i : Variable) : Instance Bit :=
  ⟨formula Bit, fun v => if v = i then {unit:=true} else blankGuard⟩

def other (i : Bit) : Bit := if i = 0 then 1 else 0

def initialCross (a c : Bit) : Instance Bit :=
  ⟨formula Bit, fun v =>
    if v = 0 then pinned (other c) a else if v = 2 then pinned c (other a)
    else {pairs := [(a,c),(other a,other c)]}⟩

def roots : List (Instance Bit) :=
  [initialCross 0 0, initialCross 0 1, initialCross 1 0, initialCross 1 1,
    initialShort 2,initialShort 0]

def subst (a b c d : List Bit) : Variable → List Bit :=
  fun v => if v = 0 then a else if v = 1 then b else if v = 2 then c else d

private theorem by_witness {w a b c d : List Bit}
    (h : Witness w a b c d) {I : Instance Bit} (eq : I.pats = formula _)
    (checks : ∀ v, (I.req v).Holds w (subst a b c d v)) : Realized I w := by
  refine ⟨subst a b c d,fun v _ => ⟨?_,checks v⟩,?_⟩
  · unfold subst
    split
    · exact h.a_ne
    split
    · exact h.b_ne
    split
    · exact h.c_ne
    · exact h.d_ne
  · intro p hp
    simp only [eq, formula, List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · simpa [instantiate,subst,List.append_assoc] using h.left
    · simpa [instantiate,subst,List.append_assoc] using h.right

private theorem pinned_ok {u w : List Bit} {p q : Bit}
    (first : u.head? = some p) (last : u.getLast? = some q) :
    (pinned p q).Holds w u := by simp [Guard.Holds,pinned,first,last]

private theorem context_ok {u w : List Bit} {p q : Bit}
    (ext : Extension w p q (other p) (other q) u) :
    (Guard.Holds {pairs := [(p,q),(other p,other q)]} w u) := by
  refine ⟨by simp,by simp,?_⟩
  intro x y h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ext.1
  · exact ext.2

theorem restricted {w a b c d : List Bit} (h : Witness w a b c d)
    (normal : Normal a c) : ∃ I ∈ roots, Realized I w := by
  rcases normal with ha | hc | diff
  · refine ⟨initialShort 0,by simp [roots],by_witness h rfl ?_⟩
    intro v
    by_cases e : v = 0
    · subst v
      simp [initialShort,Guard.Holds,subst,ha]
    · simp [initialShort,Guard.Holds,e,blankGuard]
  · refine ⟨initialShort 2,by simp [roots],by_witness h rfl ?_⟩
    intro v
    by_cases e : v = 2
    · subst v
      simp [initialShort,Guard.Holds,subst,hc]
    · simp [initialShort,Guard.Holds,e,blankGuard]
  · obtain ⟨p,q,r,s,pr,qs,al,ch,cl,ah,eb,ed⟩ := h.distinguished diff
    have opposite : ∀ x y : Bit, x ≠ y → y = other x := by decide
    have er := opposite p r pr
    have es := opposite q s qs
    subst r s
    refine ⟨initialCross p q,?_,by_witness h rfl ?_⟩
    · have cases2 : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
      rcases cases2 p with rfl | rfl <;> rcases cases2 q with rfl | rfl <;> simp [roots]
    · intro v
      have cases4 : ∀ x : Variable, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      rcases cases4 v with rfl | rfl | rfl | rfl
      · exact pinned_ok ah al
      · exact context_ok eb
      · exact pinned_ok ch cl
      · exact context_ok ed

theorem initial_reduction (h : Occurs firstCandidate.limit) :
    ∃ I ∈ roots, ∃ n, Realized I (apply codingOne (iterate n)) := by
  obtain ⟨n,a,b,c,d,occ,normal⟩ := (limit_iff_normal firstCandidate).mp h
  obtain ⟨I,mem,good⟩ := restricted occ normal
  exact ⟨I,mem,n,good⟩

#print axioms initial_reduction

end FormulaAvoidability.B5.Marked
