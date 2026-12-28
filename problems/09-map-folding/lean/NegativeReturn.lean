import LiveChild
import OuterSide
import OuterReach

/-! A negative lowest branch requires a positive-to-positive
link returning to its own exterior gap, followed by a strict
descendant on the other side of the branch. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h m u : Nat}

structure OutsideReturn (r : Road) (p x h k : Nat) : Prop where
  last : r.LastInside p x h
  out : r.Escape p h k
  pos : r.dir h=true
  nextPos : r.dir k=true
  value : r.wind x k≠0
  place : (p<k ∧ ∀ z, r.Tip z → k<z) ∨ (k<p ∧ ∀ z, r.Tip z → z<k)

theorem LastInside.returns (z : r.LastInside p x h) (c : r.Core)
    (t : r.Twig p) (s : r.dir p=false) (f : limb p x) :
    ∃ k, r.OutsideReturn p x h k := by
  have same (j : Nat) (l : j<r.len) (d : r.Port h j) : j<x ↔ h<x := by
    have live : r.Beyond p j := by
      apply Classical.byContradiction
      intro no
      have a : r.Escape p h j := ⟨z.bound,l,z.mark,d.1,z.live,no⟩
      exact Bool.noConfusion ((a.outer c t s).2.1.symm.trans d.2)
    exact z.live.outer_side c t s z.bound f live l
  obtain ⟨k,d,n⟩ := z.different c (f.bound t.within) same
  obtain ⟨v,w,g⟩ := d.outer c t s
  exact ⟨k,z,d,v,w,n,g⟩

theorem Residual.negative_return (d : r.Residual) (t : r.Twig p)
    (s : r.dir p=false) (f : limb p x) : ∃ h k, r.OutsideReturn p x h k := by
  obtain ⟨i,j,_,a,v,o,b⟩ := d.both_pressures t
  obtain ⟨u,l,z,y,_,g⟩ := b x f
  have live : r.Beyond p u :=
    ⟨v.beyond a d.toCore l (by omega),v.beyond a d.toCore (by omega) z⟩
  obtain ⟨h,_,w⟩ := d.toCore.last_inside (Nat.lt_trans z v.last) y live g
  exact ⟨h,w.returns d.toCore t s f⟩

theorem Residual.outer_cross (d : r.Residual) (t : r.Twig p)
    (s : r.dir p=false) :
    ∃ h k u, r.Escape p h k ∧ r.dir h=true ∧ r.dir k=true ∧
      r.transit k u ∧ u<r.len ∧
      ((u<p ∧ p<k ∧ ∀ z, r.Tip z → k<z) ∨
       (k<p ∧ p<u ∧ ∀ z, r.Tip z → z<k)) := by
  obtain ⟨h,k,b⟩ := d.negative_return t s (show limb p p from .inl rfl)
  rcases b.place with ⟨l,f⟩|⟨l,f⟩
  · obtain ⟨u,g,w⟩ := reaches_left b.value l
    exact ⟨h,k,u,b.out,b.pos,b.nextPos,w,Nat.lt_trans g t.within,.inl ⟨g,l,f⟩⟩
  obtain ⟨h1,k1,a⟩ := d.negative_return t s (show limb p (p+1) from .inr rfl)
  rcases a.place with ⟨w,y⟩|⟨w,y⟩
  · obtain ⟨i,m,g⟩ := t.some
    have := f i (t.leaves _ m g)
    have := y i (t.leaves _ m g)
    omega
  obtain ⟨u,g,v,o⟩ := reaches_right a.value w t.within
  exact ⟨h1,k1,u,a.out,a.pos,a.nextPos,o,v,.inr ⟨w,g,y⟩⟩

#print axioms Residual.outer_cross
end Morgan.Bank.Road
