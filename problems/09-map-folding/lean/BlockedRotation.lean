import IncidentCut

/-! A circular list that is primitive wherever one can begin. The definition does not prescribe a particular rotation. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l v w : List Nat} {x y : Nat}

private theorem cut_placement {α : Type} {s t u v : List α} (h : s++t=u++v) :
    (∃ a, u=s++a ∧ t=a++v) ∨ (∃ a, s=u++a ∧ v=a++t) := by
  induction s generalizing u with
  | nil =>
    left
    exact ⟨u,rfl,by simpa using h⟩
  | cons i s ih =>
    cases u with
    | nil => exact .inr ⟨i::s,rfl,h.symm⟩
    | cons j u =>
      obtain ⟨rfl,f⟩ := List.cons.inj h
      rcases ih f with ⟨a,rfl,g⟩|⟨a,rfl,g⟩
      · exact .inl ⟨a,rfl,g⟩
      exact .inr ⟨a,rfl,g⟩

theorem Unsplit.turn (d : r.Unsplit (v++w)) : r.Unsplit (w++v) := by
  intro a i b t u
  have z : r.FlatLower (v++w) i := u.subset (by
    intro k e
    rw [List.mem_append] at e ⊢
    exact e.symm)
  rcases cut_placement t with ⟨p,rfl,f⟩|⟨p,rfl,g⟩
  · subst v
    have h := d p i (b++w) (by simp) z
    simpa using h
  cases p with
  | nil =>
    simp only [List.nil_append] at g
    rw [← g] at z d
    have h := d [] i (b++a) (by simp) z
    simpa using h
  | cons j p =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    have h := d (v++a) i p (by simp) z
    simpa using h

/-- The list is long and has no split at any available cut.
This makes no assumption about the existence of a matching. -/
structure BlockedList (r : Road) (x : Nat) (l : List Nat) : Prop where
  tour : r.Tour x l
  long : 2 < l.length
  blocked : r.Unsplit l

theorem SplitFailure.blockedList (d : r.SplitFailure x l) (c : r.Core) (m : 2<l.length) :
    r.BlockedList x l := ⟨d.bySplits.tour c,m,d.unsplit c⟩

theorem BlockedList.rotate (d : r.BlockedList x (v++y::w))
    (h : r.FlatLower (v++y::w) y) : r.BlockedList y ((y::w)++v) := by
  refine ⟨d.tour.rebase h,?_,d.blocked.turn⟩
  have m := d.long
  simp at m ⊢
  omega

theorem BlockedList.primitive (d : r.BlockedList x l) : r.PrimitiveList l := by
  cases l with
  | nil => have := d.long; simp at this
  | cons i v => simpa using d.blocked [] i v rfl d.tour.start_on_first

theorem BlockedList.shape (d : r.BlockedList x l) :
    ∃ i v j, l = i :: v ++ [j] := by
  have m := d.long
  cases l with
  | nil => simp at m
  | cons i w =>
    cases h : w.reverse with
    | nil =>
      have e : w=[] := by simpa using congrArg List.reverse h
      simp [e] at m
    | cons j t =>
      have e : w=t.reverse++[j] := by simpa using congrArg List.reverse h
      exact ⟨i,t.reverse,j,congrArg (List.cons i) e⟩

#print axioms BlockedList.rotate

end Morgan.Bank.Road
