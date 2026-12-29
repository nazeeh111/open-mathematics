import BandRim

/-! When a positive step and its descendants all occur in the interval from the first leaf to the last, the projected crossings of that step are exactly its group members. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x y h : Nat}

/-- A pair of leaves encloses the whole subtree in input order. -/
def Confined (r : Road) (p : Nat) :=
  ∃ x y, r.Tip x ∧ r.Tip y ∧ ∀ k, k<r.len → r.touch p k → x≤k ∧ k≤y

theorem Confined.descend (z : r.Confined p) (t : r.touch p k) : r.Confined k := by
  obtain ⟨x,y,s,f,g⟩ := z
  exact ⟨x,y,s,f,fun i b w => g i b (t.compose w)⟩

theorem Confined.contains_step (z : r.Confined p) (v : r.Branch p) :
    r.InBand p p := by
  obtain ⟨x,y,s,f,g⟩ := z
  exact ⟨x,y,s,f,g p v.within (.inl rfl)⟩

theorem Confined.crossing (z : r.Confined p) (v : r.Central p)
    (c : r.Core) (l : k<r.len) : r.Unbroken p k ↔ r.Member p k := by
  constructor
  · intro w
    rcases w.1 with rfl|a
    · exact .inl ⟨rfl,v.pos⟩
    obtain ⟨q,m,d,t⟩ := c.good.first_branch l a
    have b : r.Branch q := ⟨m,c.good.child v.within m v.pulse d.1.2⟩
    have g := (z.descend (.inr d.1)).contains_step b
    have n : r.dir q=false := by
      cases e : r.dir q
      · rfl
      exact (w.2 q (g.inner c (Nat.le_refl _) (Nat.le_refl _) b.pulse e) d.1 t).elim
    rcases t with rfl|t
    · exact .inr ⟨d,n⟩
    obtain ⟨x,y,s,f,e,u⟩ := g
    have i : x<q := by
      exact Nat.lt_of_le_of_ne e (by rintro rfl;exact s.none _ l t)
    have j : q<y := by
      exact Nat.lt_of_le_of_ne u (by rintro rfl;exact f.none _ l t)
    obtain ⟨h,o,a',b'⟩ := c.good.first_branch l t
    obtain ⟨g',i',j'⟩ := c.inner_child s f i j b.pulse n o a'
    exact (w.2 h ⟨⟨o,c.good.child m o b.pulse a'.1.2⟩,g',x,y,s,f,i',j'⟩
      (d.1.trans a'.1) b').elim
  rintro (⟨rfl,_⟩|⟨d,u⟩)
  · exact v.own
  refine ⟨.inr d.1,?_⟩
  intro h b a t
  rcases t with rfl|t
  · exact Bool.noConfusion (b.pos.symm.trans u)
  exact d.2 h b.within a t

theorem Extremes.group (z : r.Extremes p i j) (v : r.Confined p) (c : r.Core) :
    r.GroupRange p i j := by
  have f := z.step
  have o := z.order
  have l := z.bound
  exact ⟨f.toBranch,l,(v.crossing f c (by omega : i<r.len)).mp z.first,
    (v.crossing f c l).mp z.last,
    fun k m w => z.early _ m ((v.crossing f c (by omega : k<r.len)).mpr w),
    fun k m n w => z.late _ m n ((v.crossing f c n).mpr w)⟩

theorem Confined.range_band (v : r.Confined p) (z : r.Extremes p i j) :
    r.InBand i j := by
  obtain ⟨x,y,s,t,w⟩ := v
  have := z.order
  have m := z.bound
  exact ⟨x,y,s,t,(w i (by omega) z.first.1).1,(w j m z.last.1).2⟩

#print axioms Confined.crossing
#print axioms Extremes.group
end Morgan.Bank.Road
