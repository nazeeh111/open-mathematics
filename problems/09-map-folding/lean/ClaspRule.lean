import ClaspContact

/-! A single-transit contraction is always sound, even if the
center of the deleted interval is invisible from both ends. -/
namespace Morgan.Bank.Road

variable {r : Road} {i j k : Nat}

theorem Twin.links (d : r.Twin i j) (g : r.Good) (l : k<r.len)
    (p : k%2=i%2) (x : k≠i) (y : k≠j) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  rcases d with d|d
  · exact d.links g l p x y
  exact (d.links g l (p.trans d.goes.1.symm) y x).symm

theorem Twin.nesting (d : r.Twin i j) (g : r.Good) (a : r.Active) (f : i<j) :
    r.Nesting i j := by
  obtain ⟨l,u⟩ := d.bounds
  have p := d.page
  have z := g.onSame (Nat.le_of_lt l) (Nat.le_of_lt u) p
  obtain ⟨s,t⟩ := d.hooks g a
  have m : r.straight i ∧ r.read i (i+1)=r.read j (j+1) := by
    rcases d with d|d
    · exact ⟨d.pulse,d.same g a⟩
    exact ⟨g.child u l d.pulse d.goes.2,(d.same g a).symm⟩
  refine ⟨⟨by omega,u,by omega,by rw [g.flip u,z],s.to_out,?_⟩,
    ⟨by omega,u,p,by rw [g.flip l,z],t.to_out,?_⟩,m.1,m.2,s.mark,t.mark⟩
  · intro k h e v
    exact (d.links g h e (by omega) (by omega)).1
  intro k x y e
  exact (d.links g (by omega) e (by omega) (by omega)).2

theorem Only.solve (d : r.Only i j) (s : Shorter r.len) : r.Solved := by
  intro g v l h
  have a := g.active v h
  rcases Nat.lt_or_gt_of_ne (show i≠j by
    intro z; subst j; exact no_self _ _ d.goes) with f|f
  · exact (Twin.nesting (.inl d) g a f).solve s g v l h
  exact (Twin.nesting (.inr d) g a f).solve s g v l h

#print axioms Only.solve
end Morgan.Bank.Road
