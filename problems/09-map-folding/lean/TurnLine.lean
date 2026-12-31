import AdjacentGates

/-! All gates leaving the interior of U form a chain on each page
when a step incident to U turns inward and higher exits are linear. -/
namespace Ribbon

noncomputable section
open Classical
namespace Zone
variable {q : Zone} {x y z p i j k l a b c d : Nat} {s t : Bool}

variable {M P : SetN} {K n o u v : Nat} {w' : Order} {r z' : Bool}

theorem Inward.is_outer (f : q.Inward x) (g : q.gate i)
    (u : External q.n q.w (q.out x)) (h : q.branch i) : q.out i=q.out x := by
  apply Classical.byContradiction
  intro d
  have a := (f.inside _ g.edge.left).mp g.inn
  have b := mt (f.inside _ g.edge.right).mpr g.out
  exact no_lower_branch g (u g.edge (.inr a) (Ne.symm d) b) (.inl rfl) h

theorem Inward.other (f : q.Inward x) (g : q.gate i) (o : q.out i=q.out x) : q.Inward i :=
  ⟨g,fun k l => by rw [o];exact f.inside k l⟩

theorem incident_edge (a : 0<i) (b : i<n) (p : Nat) (u : p<2) : ∃ j, Edge n p i j := by
  by_cases e : p=i%2
  · exact ⟨i+1,by rw [e];exact forward b⟩
  exact ⟨i-1,by omega,by omega,.inr ⟨by omega,by omega⟩⟩

theorem Inward.uniqueTop (f : q.Inward x) (u : External q.n q.w (q.out x))
    (a : 0<q.out x) (b : q.out x<q.n)
    (d : q.child q.n i) (e : q.child q.n j) (c : i%2=j%2) : i=j := by
  obtain ⟨y,g⟩ := incident_edge a b (i%2) (by omega)
  by_cases z : q.B y
  · have w : ¬q.B (q.out x) := f.gate.out
    obtain ⟨m,_,h⟩ := g.rev.gate z w
    have k : q.Inward (edge y (q.out x)) := f.other m h
    have l := g.rev.page.symm
    have eq (r : Nat) (v : q.child q.n r) (p : (edge y (q.out x))%2=r%2) :
        edge y (q.out x)=r := (k.dominates v.1 p).resolve_right (maximal v)
    exact (eq i d l).symm.trans (eq j e (l.trans c))
  have t := e.1.edge
  rw [← c] at t
  exact sibling_eq d e (of_compare d.1 e.1 c (u g (.inl rfl) g.diff (mt (f.inside _ g.right).mpr z) d.1.edge t
    ((f.inside _ d.1.edge.left).mp d.1.inn) (mt (f.inside _ d.1.edge.right).mpr d.1.out)
    ((f.inside _ e.1.edge.left).mp e.1.inn) (mt (f.inside _ e.1.edge.right).mpr e.1.out)))

theorem Inward.onlyTwo (f : q.Inward x) (u : External q.n q.w (q.out x))
    (a : 0<q.out x) (b : q.out x<q.n) (i j k : Nat)
    (d : q.child q.n i) (e : q.child q.n j) (m : q.child q.n k) :
    i=j ∨ i=k ∨ j=k := by
  by_cases c : i%2=j%2
  · exact .inl (f.uniqueTop u a b d e c)
  by_cases r : i%2=k%2
  · exact .inr (.inl (f.uniqueTop u a b d m r))
  exact .inr (.inr (f.uniqueTop u a b e m (by omega)))

theorem Inward.unbranched (f : q.Inward x) (u : External q.n q.w (q.out x))
    (a : 0<q.out x) (b : q.out x<q.n) (m : Best q.n q.w) (g : q.gate y) : ¬q.branch y := by
  intro h
  have o := f.is_outer g u h
  have r := f.other g o
  obtain ⟨i,j,k,l,v,w,z⟩ := event_of_escape g h (escapeTurn m r)
  obtain ⟨t,_,d,e,p⟩ := repeat_event v w g z
  have t1 := branch_of_event v w p
  have t2 : q.gate t := by
    obtain ⟨_,_,c,_⟩ := t1
    rcases c.vert with c|c
    · rw [c,root_two v w (f.onlyTwo u a b)] at p;contradiction
    exact c
  have t3 := f.is_outer t2 u t1
  exact different_label r (f.other t2 t3) (o.trans t3.symm) (Ne.symm d) h e.symm

theorem Inward.line (f : q.Inward x) (u : External q.n q.w (q.out x))
    (a : 0<q.out x) (b : q.out x<q.n) (m : Best q.n q.w) :
    Line q.n q.w (x%2) (q.out x) := by
  intro i j k l d e w z t r
  obtain ⟨g,v,_⟩ := d.gate ((f.inside _ d.left).mpr w) (mt (f.inside _ d.right).mp z)
  obtain ⟨p,y,_⟩ := e.gate ((f.inside _ e.left).mpr t) (mt (f.inside _ e.right).mp r)
  have h := f.dominates g d.page
  have k1 := f.dominates p e.page
  have c : q.weak (edge i j) (edge k l) ∨ q.weak (edge k l) (edge i j) := by
    rcases h with eq|h
    · rw [← eq];exact .inl k1
    rcases k1 with eq|k1
    · rw [← eq];exact .inr h.wk
    exact noFork f.gate (fun _ o => f.unbranched u a b m (o.elim
      (fun s => s ▸ f.gate) above.bot)) h k1
  have d0 : comparable q.w (q.h (edge i j)) (q.h (edge k l)) := by
    rcases c with (d1|d1)|(d1|d1)
    · exact .inl (congrArg q.h d1)
    · exact .inr (.inl d1.ins)
    · exact .inl (congrArg q.h d1.symm)
    exact .inr (.inr d1.ins)
  unfold Zone.h at d0; rwa [v,y] at d0

#print axioms Inward.line

end Zone
end

end Ribbon
