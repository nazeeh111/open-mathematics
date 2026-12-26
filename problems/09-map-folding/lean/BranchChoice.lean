import BranchEar

/-! Either the arm pairs two leaves that can be clipped off, or the
parent has only one child. The latter may have arbitrary descendants. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y : Nat}

theorem Useful.join (f : r.Useful p m i j) (c : r.Core) (t : r.Fan p)
    (a : r.freePair i j) (ih : ActiveBefore r.len) : r.Paper := by
  have q := f.lt
  have l := Nat.lt_trans f.lt f.last
  have u := f.last
  have s := f.beginLeaf
  have z := f.endLeaf
  have h := f.quiet
  have e : r.Port p i := ⟨f.firstChild,t.branches _ l f.firstChild⟩
  have b : r.Port p j := ⟨f.lastChild,t.branches _ u f.lastChild⟩
  by_cases y : i=0
  · have := c.edge_sibling t.within t.pulse l u e b (.inl rfl) (.inl y)
    exact c.all_negative s z y (by omega) h
  by_cases y1 : j+1=r.len
  · have := c.edge_sibling t.within t.pulse u l b e (.inr rfl) (.inr y1)
    omega
  exact (c.sealed_between s z h).flatten (s.clips z c t.within t.pulse f.into f.out q a)
    c (by omega) (by omega) s.pulse z.pulse e.2 b.2 ih

theorem Selected.solve (z : r.Selected p m) (c : r.Core)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := z.toFan
  obtain ⟨i,l,f⟩ := c.good.has_port t.within t.pulse c.active t.positive
  by_cases d : ∃ i j, r.Useful p m i j
  · obtain ⟨i,j,b⟩ := d
    obtain ⟨u,v,w,h⟩ := b.innerEar t.branch c.good z.arm z
    exact w.join c t h ih
  obtain ⟨x,y,h,q,h1⟩ := z.cover i l f.1
  have h2 := (h.inner_or_parent f.1.1 q).resolve_left (fun a => d ⟨_,_,h1 a⟩)
  have unique (j : Nat) (b : j<r.len) (w : r.Direct p j) : j=i := by
    obtain ⟨u,v,s,q1,e⟩ := z.cover j b w
    have s1 := (s.inner_or_parent w.1 q1).resolve_left (fun a => d ⟨_,_,e a⟩)
    have := h.branchSeparate s t.branch c.good z.arm
    have := h.lt
    have := s.lt
    omega
  have o : r.Single p i :=
    ⟨⟨t.within,l,t.pulse,t.positive,f,fun _ u w => unique _ u w.1⟩,unique⟩
  exact o.used c ih

#print axioms Selected.solve
end Morgan.Bank.Road
