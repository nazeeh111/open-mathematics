import RepeatedSide

/-! The two steps at the ends of a visit both lie outside its runs.
Any hinge in a lower branch has both of its columns outside the visit.
Hence an endpoint with a descendant gives a repeated lower value. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y w u : Nat}

theorem Excursion.within_run (b : r.Excursion p i j) (f : r.Fan p)
    (c : r.Core) (l : i<x) (h : x≤j) (e : r.InRun x y) : i<y ∧ y≤j := by
  have u := b.last
  have v := b.lt
  have a := e i (by omega) (f.straight c.good (by omega) b.enter)
  have d := e j u (f.straight c.good u b.leave)
  omega

theorem Excursion.deep (b : r.Excursion p i j) (f : r.Isolated p)
    (c : r.Core)
    (l : i<x) (h : x≤j)
    (w : r.transit p k)
    (a : limb k y) (n : k≠i) (m : k≠j) : ¬r.InRun x y := by
  intro t
  have v := b.within_run f.toFan c l h t
  have z : ¬ (i<k ∧ k<j) := fun q => (b.visit f c).gap k q.1 q.2 (.inr w)
  unfold limb at a
  omega

theorem Excursion.nonleaf (b : r.Excursion p i j) (f : r.Isolated p) (c : r.Core)
    (d : r.Direct p i) (e : r.Direct p j)
    (l : i<x) (h : x≤j)
    (u : k<r.len) (q : r.Direct p k) (a : limb k x) (t : ¬r.Tip k) : r.Repeated x := by
  have v := c.good.child f.within u f.pulse q.1.2
  apply Classical.byContradiction
  intro no
  apply t
  refine ⟨u,v,?_⟩
  intro y m w
  obtain ⟨z,o,g,_⟩ := c.good.first_branch m w
  obtain ⟨r1,r2,r3⟩ := g.1.both a
  have y0 : r.Door k z x r1 := ⟨u,o,v,g,a,r2,r3⟩
  have ni : z≠i := by rintro rfl;exact d.2 k u q.1 g.1
  have nj : z≠j := by rintro rfl;exact e.2 k u q.1 g.1
  exact no (y0.from_negative c (f.branches k u q)
    (b.deep f c l h (q.1.trans g.1) r2 ni nj))

theorem Excursion.repeated (b : r.Excursion p i j) (f : r.Isolated p)
    (c : r.Core) (d : r.Direct p i) (e : r.Direct p j) (v : ¬r.Tip i ∨ ¬r.Tip j) :
    ∃ x, i<x ∧ x≤j ∧ r.Repeated x := by
  have l := b.lt
  have m := b.last
  rcases v with t|t
  · exact ⟨i+1,by omega,by omega,b.nonleaf f c d e (by omega) (by omega)
      (by omega) d (.inr rfl) t⟩
  exact ⟨j,l,by omega,b.nonleaf f c d e l (by omega) m e (.inl rfl) t⟩

#print axioms Excursion.repeated
end Morgan.Bank.Road
