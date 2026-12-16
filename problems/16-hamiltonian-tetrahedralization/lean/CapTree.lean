import Std

/-!
The single-cap side test on every rooted binary tree.
A leaf supplies a fixed bit at a side. The two children of a fork
and its parent port are the three sides of a triangle.
-/
namespace CapTree

inductive Tree where
  | side (b : Bool)
  | fork (l r : Tree)
  deriving Repr

def mixed (a b c : Bool) : Prop := ¬(a = b ∧ b = c)

def legal : Tree → Bool → Prop
  | .side b, k => k = b
  | .fork l r, k =>
      ∃ a b : Bool, legal l a ∧ legal r b ∧ mixed a b k

/-- A bit is excluded by leaves with the alternating triangle rule.
    For a leaf the excluded edge color is the opposite of its given color. -/
def excluded : Tree → Bool → Prop
  | .side b, k => k ≠ b
  | .fork l r, k => excluded l (!k) ∧ excluded r (!k)

theorem alternatives (t : Tree) :
    (∀ k, legal t k ↔ ¬excluded t k) ∧ (∃ k, legal t k) := by
  induction t with
  | side b =>
    exact ⟨fun _ => by simp [legal, excluded], b, rfl⟩
  | fork l r hl hr =>
    obtain ⟨il, a, ha⟩ := hl
    obtain ⟨ir, b, hb⟩ := hr
    constructor
    · intro k
      rw [legal, excluded]
      constructor
      · rintro ⟨u,v,hu,hv,hneq⟩ ⟨el,er⟩
        have eu : u ≠ !k := fun h => (il u).mp hu (h.symm ▸ el)
        have ev : v ≠ !k := fun h => (ir v).mp hv (h.symm ▸ er)
        apply hneq
        cases k <;> cases u <;> cases v <;> simp at eu ev ⊢
      · intro h
        by_cases q : excluded l (!k)
        · exact ⟨a, !k, ha, (ir _).mpr (fun w => h ⟨q,w⟩), by
            cases k <;> simp [mixed]⟩
        · exact ⟨!k, b, (il _).mpr q, hb, by
            cases k <;> cases b <;> simp [mixed]⟩
    · exact ⟨!b,a,b,ha,hb,by cases b <;> simp [mixed]⟩

theorem checkerboard (a b c : Tree) :
    (¬∃ i j k : Bool, legal a i ∧ legal b j ∧ legal c k ∧ mixed i j k) ↔
    ∃ x : Bool, excluded a (!x) ∧ excluded b (!x) ∧ excluded c (!x) := by
  obtain ⟨ia,i,hi⟩ := alternatives a
  obtain ⟨ib,j,hj⟩ := alternatives b
  obtain ⟨ic,k,hk⟩ := alternatives c
  constructor
  · intro h
    have h0 : i = j ∧ j = k := by
      apply Classical.byContradiction
      intro h1
      exact h ⟨i,j,k,hi,hj,hk,h1⟩
    obtain ⟨rfl,rfl⟩ := h0
    refine ⟨i,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro q
      exact h ⟨!i,i,i,(ia _).mpr q,hj,hk,by cases i <;> simp [mixed]⟩
    · apply Classical.byContradiction
      intro q
      exact h ⟨i,!i,i,hi,(ib _).mpr q,hk,by cases i <;> simp [mixed]⟩
    · apply Classical.byContradiction
      intro q
      exact h ⟨i,i,!i,hi,hj,(ic _).mpr q,by cases i <;> simp [mixed]⟩
  · rintro ⟨x,ea,eb,ec⟩ ⟨u,v,w,au,bv,cw,n⟩
    have ha := (ia u).mp au
    have hb := (ib v).mp bv
    have hc := (ic w).mp cw
    have force {Q : Bool → Prop} {y : Bool} (q : Q (!x)) (p : ¬Q y) : y=x := by
      cases x <;> cases y <;> first | rfl | exact (p q).elim
    exact n ⟨(force ea ha).trans (force eb hb).symm,
             (force eb hb).trans (force ec hc).symm⟩

#print axioms alternatives
#print axioms checkerboard
end CapTree
