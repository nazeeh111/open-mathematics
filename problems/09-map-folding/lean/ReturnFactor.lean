import CutConflict

/-! Split a closed list into its primitive pieces before discarding any coordinates. A failure must occur on one of these pieces. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w t : List Nat} {x : Nat} {S : Nat → Prop}

/-- The prefix and suffix both close on the old set of coordinates. -/
def Piece (r : Road) (S : Nat → Prop) (l v : List Nat) :=
  ∃ u w, l=u++v++w ∧ r.Retrace S u ∧ r.Retrace S w ∧
    r.IrreducibleReturn S v ∧ v ≠ []

theorem Piece.first (d : r.Piece S l t) (f : r.Retrace S w) :
    r.Piece S (l++w) t := by
  obtain ⟨a,b,rfl,v,u,h,g⟩ := d
  exact ⟨a,b++w,by simp,v,u.join f,h,g⟩

theorem Piece.last (d : r.Piece S l t) (f : r.Retrace S v) :
    r.Piece S (v++l) t := by
  obtain ⟨a,b,rfl,w,u,h,g⟩ := d
  exact ⟨v++a,b,by simp,f.join w,u,h,g⟩

theorem Retrace.pieces (h : r.Retrace S l)
    (f : ∀ t, r.Piece S l t → r.Selection t) : r.Selection l := by
  generalize eq : l.length=n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases g : l=[]
    · subst l;exact .nil
    by_cases a : ∃ v w, l=v++w ∧ r.Retrace S v ∧ r.Retrace S w ∧ v≠[] ∧ w≠[]
    · obtain ⟨v,w,rfl,x,y,b,c⟩ := a
      have := List.length_pos_iff.mpr b
      have := List.length_pos_iff.mpr c
      rw [List.length_append] at eq
      exact .join (ih v.length (by omega) x (fun t m => f t (m.first y)) rfl)
        (ih w.length (by omega) y (fun t m => f t (m.last x)) rfl)
    refine f l ⟨[],[],by simp,.nil,.nil,⟨h,?_⟩,g⟩
    intro v w u x y
    by_cases b : v=[]
    · exact .inl b
    exact .inr (Classical.byContradiction fun c => a ⟨v,w,u,x,y,b,c⟩)

theorem Piece.tour (d : r.Piece (retained l) l t) (a : r.Tour x l) :
    r.Tour x t := by
  obtain ⟨v,w,rfl,e,f,g,_⟩ := d
  have b := (a.cut (e.join g.1) f).1
  exact (b.cut (e.restrict (fun _ u => List.mem_append.mpr (.inl u)))
    (g.1.restrict (fun _ u => List.mem_append.mpr (.inl u)))).2

theorem Piece.short (d : r.Piece S l t) (neq : l ≠ t) : t.length < l.length := by
  obtain ⟨v,w,rfl,_⟩ := d
  rw [List.length_append,List.length_append]
  cases v <;> cases w <;> simp_all <;> omega

#print axioms Retrace.pieces
#print axioms Piece.tour

end Morgan.Bank.Road
