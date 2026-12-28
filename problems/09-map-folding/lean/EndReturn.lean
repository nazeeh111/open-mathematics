import EndPath

/-! If the first descent from an end stops at a lowest nonleaf,
a blocking visit forces a positive-to-positive link above that end.
A lowest nonleaf two levels further down instead forces a negative
ancestor of the end in its own interval between leaves. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q e x y m u v : Nat}

theorem Good.leave_to (g : r.Good) (l : i<r.len) (s : r.straight i)
    (h : r.Beyond p i) (u : j<r.len) (v : r.transit i j)
    (stop : ¬r.Beyond p j) :
    ∃ a b, r.touch i a ∧ r.Escape p a b ∧ r.touch b j := by
  generalize z : r.spanSize i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨k,m,d,t⟩ := g.first_branch u v
    by_cases q : r.Beyond p k
    · have w := t.resolve_left (by rintro rfl; contradiction)
      have := g.smaller_span m d.1
      obtain ⟨a,b,x,f,r1⟩ := ih _ (by omega : r.spanSize k<n) m
        (g.child l m s d.1.2) q w rfl
      refine ⟨a,b,.inr ?_,f,r1⟩
      rcases x with rfl|x
      · exact d.1
      exact d.1.trans x
    exact ⟨i,k,.inl rfl,⟨l,m,s,d,h,q⟩,t⟩

theorem not_beyond_end (r : Road) (edge : e=0 ∨ e=r.len-1)
    (o : 0<r.len) (l : p<r.len) : ¬r.Beyond p e := by
  intro h
  rcases edge with eq|eq
  · exact h.1 (by rw [eq,wind_zero])
  exact h.2 (by rw [eq,Nat.sub_add_cancel o,wind_end l])

theorem Residual.enclosed_live (d : r.Residual) (t : r.Twig p)
    (b : limb p x) (z : r.ClearAway p x) :
    ∃ k, r.EnclosedBy p k ∧ k<r.len ∧ r.straight k ∧ r.dir k=true ∧
      r.transit k p ∧ r.Beyond p k := by
  obtain ⟨m,i,j,f,v,q,_⟩ := d.route t
  obtain ⟨k,l,u,w,g,h⟩ := v.ancestor d t f.arm b z q
  have := v.last
  exact ⟨k,⟨i,j,t.leaves i (Nat.lt_trans v.lt v.last) v.into,
    t.leaves j v.last v.out,v.into,v.out,l,u,v.off⟩,by omega,w,g,h,
    v.beyond f d.toCore l (by omega),v.beyond f d.toCore (by omega) u⟩

theorem EndPath.over (f : r.EndPath e p) (d : r.Residual)
    (t : r.Twig p) :
    r.dir p=false ∧ ∃ a b, r.Escape p a b ∧ r.dir a=true ∧ r.dir b=true ∧
      r.transit b e := by
  obtain ⟨x,h,z⟩ := f.here.plain
  have g : r.dir p=false := by
    cases b : r.dir p
    · rfl
    exact (d.pressure t b f.here.outside h z).elim
  obtain ⟨k,v,l,s,_,w,m⟩ := d.enclosed_live t h (z.away p (h.bound t.within))
  obtain ⟨a,b,_,r1,r2⟩ := d.good.leave_to l s m f.top.within (f.back l s w v)
    (not_beyond_end r f.edge d.ends.1 t.within)
  have ga : r.dir a=true := by
    cases z1 : r.dir a
    · exact Bool.noConfusion (g.symm.trans (r1.negative t d.toCore z1).1)
    rfl
  obtain ⟨_,gb,hb⟩ := r1.positive t d.toCore ga
  refine ⟨g,a,b,r1,ga,gb,r2.resolve_left ?_⟩
  intro eq
  have := t.within
  obtain ⟨i,j,y1,y2,_,_,_,_,_⟩ := v
  have := y2.within
  have := y1.within
  rcases hb with ⟨_,q⟩|⟨_,q⟩ <;> have := q i y1 <;> have := f.edge <;> omega

theorem EndPath.over_inner (f : r.EndPath e p) (d : r.Residual) (z : r.OuterLast p)
    (l : q<r.len) (h : r.Direct p q) (u : x<r.len) (j : r.Direct q x)
    (t : r.Twig x) :
    ¬r.Outlying x ∧ ∃ a b, r.Escape x a b ∧ r.dir a=false ∧
      r.transit a e ∧ (∀ i, r.Tip i → (i<x ↔ i<a)) := by
  have c := d.toCore
  obtain ⟨g,y,w,y1⟩ := z.grandchild c l h u j
  obtain ⟨k,v,b,s,r1,r2,m⟩ := d.enclosed_live t w y1
  have nkq : k≠q := by
    rintro rfl
    exact Bool.noConfusion (r1.symm.trans (z.negative c l h))
  have nkp : k≠p := by
    rintro rfl
    obtain ⟨i,j,a1,a2,_,_,_,_,_⟩ := v
    have := f.here.outside i j a1 a2
    omega
  have kq := j.move_up c l (d.good.child z.within l z.pulse h.1.2) u b s nkq r2
  have kp := h.move_up c z.within z.pulse l b s nkp kq
  obtain ⟨a,b,_,a1,a2⟩ := d.good.leave_to b s m f.top.within (f.back b s kp v)
    (not_beyond_end r f.edge d.ends.1 t.within)
  have na := a1.sign t c g
  refine ⟨d.surround t g w y1,a,b,a1,na,?_,(a1.negative t c na).2.2⟩
  rcases a2 with rfl|y2
  · exact a1.child.1
  exact a1.child.1.trans y2

#print axioms EndPath.over
#print axioms EndPath.over_inner
end Morgan.Bank.Road
