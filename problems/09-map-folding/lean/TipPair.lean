import TwigGap

/-! Either both leaf steps are internal, or they occupy the two ends.
In the second case a negative interval spans the whole word. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x : Nat}

theorem Twig.port (t : r.Twig p) (c : r.Core)
    (l : i<r.len) (h : r.transit p i) : r.Port p i := by
  refine ⟨⟨h,?_⟩,((t.leaves _ l h).ground c.active).1⟩
  exact fun k u d e => (t.leaves _ u d).none i l e

theorem Core.edge_sibling (c : r.Core) (b : p<r.len) (f : r.straight p)
    (l : i<r.len) (u : j<r.len) (v : r.Port p i) (w : r.Port p j)
    (a : limb i x) (e : r.external x) : j=0 ∨ j+1=r.len := by
  obtain ⟨y,y1,y2⟩ := v.1.1.covered a
  obtain ⟨z,z1,z2⟩ := w.1.1.both y1
  have d : r.Door p i y x := ⟨b,l,f,v.1,y1,a,y2⟩
  have d' : r.Door p j y z := ⟨b,u,f,w.1,y1,z1,z2⟩
  have h := d'.shared d c (w.negative c.good b f u z1) (v.negative c.good b f l a)
  have := c.on_edge (z1.bound u) (h.trans e.at_zero)
  unfold limb at z1
  omega

def negativeGap (r : Road) (i j : Nat) :=
  ∀ k, i<k → k<j → r.straight k → r.dir k=false

theorem Core.all_negative (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (a : i=0) (b : j+1=r.len) (d : r.negativeGap i j) : r.Paper := by
  apply c.active.trivial
  intro k l p m v h
  by_cases e : k=i
  · subst k;exact s.none _ v h
  by_cases w : k=j
  · subst k;exact t.none _ v h
  obtain ⟨z,x,q,_⟩ := c.good.first_branch v h
  obtain ⟨g,y,k1⟩ := c.inner_child s t (by omega) (by omega) p
    (d _ (by omega) (by omega) p) x q
  exact Bool.noConfusion (g.symm.trans (d _ y k1 (c.good.child l x p q.1.2)))

theorem Twig.join (t : r.Twig p) (c : r.Core)
    (q : i<j) (l : i<r.len) (u : j<r.len) (v : r.transit p i) (w : r.transit p j)
    (a : r.freePair i j) (h : r.negativeGap i j) (ih : ActiveBefore r.len) : r.Paper := by
  have s := t.leaves _ l v
  have z := t.leaves _ u w
  have e := t.port c l v
  have b := t.port c u w
  by_cases y : i=0
  · have := c.edge_sibling t.within t.pulse l u e b (.inl rfl) (.inl y)
    exact c.all_negative s z y (by omega) h
  by_cases y1 : j+1=r.len
  · have := c.edge_sibling t.within t.pulse u l b e (.inr rfl) (.inr y1)
    omega
  exact (c.sealed_between s z h).flatten (s.clips z c t.within t.pulse v w q a)
    c (by omega) (by omega) s.pulse z.pulse e.2 b.2 ih

#print axioms Twig.join


end Morgan.Bank.Road
