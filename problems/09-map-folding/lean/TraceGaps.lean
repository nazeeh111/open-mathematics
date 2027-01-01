import TraceRotate

/-! On a rotated or restricted list every interruption of the original
sequence is still a free gap. The base of the tour may itself be deleted. -/
namespace Morgan.Trace

open Morgan.Bank Morgan.Bank.Road

variable {r : Road} {i j k n x y p : Nat} {v w u l t : List Nat}


theorem overlap {α : Type} {a b c d : List α} (h : a++b=c++d) :
    (∃ e, c=a++e ∧ b=e++d) ∨ (∃ e, a=c++e ∧ d=e++b) := by
  induction a generalizing c with
  | nil => exact .inl ⟨c,rfl,h⟩
  | cons i a ih =>
    cases c with
    | nil => exact .inr ⟨i::a,rfl,h.symm⟩
    | cons j c =>
      obtain ⟨rfl,q⟩ := List.cons.inj h
      rcases ih q with ⟨e,rfl,f⟩|⟨e,rfl,f⟩
      · exact .inl ⟨e,rfl,f⟩
      exact .inr ⟨e,rfl,f⟩

def NoJump (r : Road) (l : List Nat) :=
  ∀ v i w, l=v++i::w → Free r v (i::w) ∨ ∃ j∈l, r.successive j i

theorem noJump_start (c : r.Core) : NoJump r (r.pulseList 0 r.len) := by
  intro v i w h
  have f : i∈r.pulseList 0 r.len := by rw [h];simp
  by_cases t : i=0
  · cases v with
    | nil => exact .inl (.inl .nil)
    | cons j v =>
      have a := c.tour.order
      rw [h] at a
      have b := (List.pairwise_append.mp a).2.2 j (by simp) i (by simp)
      unfold afterCut at b
      omega
  have a := c.tour.steps i f
  obtain ⟨j,p,q,e⟩ := previous r (show 0<i by omega) c.first
  have b : r.Branch j := ⟨Nat.lt_trans p a.within,q⟩
  exact .inr ⟨j,b.in_full,p,a.within,q,a.pulse,e⟩

theorem NoJump.rotate (h : NoJump r (v++w)) (d : r.Tour x (v++w))
    (c : r.Core) (a : Free r v w) : NoJump r (w++v) := by
  intro l i t e
  rcases overlap e with ⟨g,rfl,rfl⟩|⟨g,rfl,q⟩
  · rcases h g i (t++w) (by simp) with b|⟨j,m,s⟩
    · left
      exact (b.between a d c).symm
    exact .inr ⟨j,List.mem_append.mpr (List.mem_append.mp m).symm,s⟩
  cases g with
  | nil =>
    simp only [List.append_nil,List.nil_append] at *
    subst v
    exact .inl a.symm
  | cons j g =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj q
    rcases h (v++l) i g (by simp) with b|⟨k,m,s⟩
    · left
      rw [← List.append_assoc] at d
      exact a.between b d c
    exact .inr ⟨k,List.mem_append.mpr (List.mem_append.mp m).symm,s⟩

theorem NoJump.piece (h : NoJump r l) (d : r.Tour x l)
    (f : r.Piece (retained l) l t) : NoJump r t := by
  intro v i w e
  subst t
  obtain ⟨u,b,rfl,p,q,_⟩ := f
  rcases h (u++v) i (w++b) (by simp) with a|⟨j,m,s⟩
  · exact .inl (Free.restrict d p q (by simpa using a))
  cases v with
  | nil => exact .inl (.inl .nil)
  | cons k v =>
    exact .inr ⟨j,s.in_piece d (by simp) m,s⟩

#print axioms NoJump.rotate
#print axioms NoJump.piece

end Morgan.Trace
