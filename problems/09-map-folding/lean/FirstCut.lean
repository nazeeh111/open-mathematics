import CentralEnds

/-! Take the first step affecting any retained coordinate. The
outside cut on its last traversal is also the zero vertex.
If these traversals are the extreme leaves of its whole subtree,
a reduction follows. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x y h : Nat}

def Moves (r : Road) (k : Nat) :=
  k<r.len ∧ ∃ h, r.Central h ∧ r.touch h k

structure FirstCut (r : Road) (p i j : Nat) : Prop extends r.Extremes p i j where
  begin : ∀ k, k<i → ¬r.Moves k

theorem Core.first_cut (c : r.Core) (v : ∃ p, r.Central p) :
    ∃ p i j, r.FirstCut p i j := by
  obtain ⟨p,b⟩ := v
  obtain ⟨i,⟨l,h,t,y⟩,g⟩ := pick_first r.Moves ⟨p,b.within,p,b,.inl rfl⟩
  obtain ⟨q,w,_,a⟩ := last_central c t y
  obtain ⟨x,j,d⟩ := w.bounds
  have f := d.order
  have u := d.bound
  have ix : ¬i<x := fun z => d.early i z a
  have xi : ¬x<i := fun z => g x z ⟨by omega,q,w,d.first.1⟩
  have eq : x=i := by omega
  subst x
  exact ⟨q,i,j,d,g⟩

theorem FirstCut.clear (f : r.FirstCut p i j) (c : r.Core) :
    r.ClearCentral i ∧ r.ClearCentral (j+1) := by
  have z : r.ClearCentral i := by
    intro k d
    have l := f.order
    have := f.bound
    have u : i≤k := Nat.le_of_not_gt fun w =>
      f.begin _ w ⟨d.within,k,d,.inl rfl⟩
    have v : total (r.signal k) i=0 := no_contribution
      (fun h b a => f.begin _ b ⟨by omega,k,d,.inr a⟩)
    rw [wind,crossing,if_neg (by omega),v,Int.mul_zero]
  exact ⟨z,fun _ d => (f.same c _ d).symm.trans (z _ d)⟩

theorem FirstCut.leftmost (f : r.FirstCut p i j) : ∀ k, k<i → ¬r.touch p k := by
  intro k b a
  have := f.order
  have := f.bound
  exact f.begin _ b ⟨by omega,_,f.step,a⟩

theorem Residual.first_cut (d : r.Residual) : ∃ p i j, r.FirstCut p i j := by
  obtain ⟨_,_,_,k,_,_,i,j,g⟩ := d.obstruction
  obtain ⟨_,_,v,_⟩ := g.inside
  have t := g.twig.leaves i (Nat.lt_trans v.lt v.last) v.into
  have s := g.twig.leaves j v.last v.out
  exact d.toCore.first_cut
    ⟨k,⟨Nat.lt_trans g.kright v.last,g.kmark⟩,g.ksign,i,j,t,s,g.kleft,g.kright⟩

theorem FirstCut.escapes (f : r.FirstCut p i j) (d : r.Residual)
    (s : r.Tip i) (t : r.Tip j) (l : 0<i) (u : j+1<r.len) :
    ∃ k, j<k ∧ k<r.len ∧ r.transit p k ∧
      ∃ q, r.Central q ∧ r.transit p q ∧ r.touch q k := by
  have g := f.order
  have ne : i≠p := by rintro rfl; exact f.step.not_tip d.toCore s
  have z : ∃ k, j<k ∧ k<r.len ∧ r.touch p k := by
    apply Classical.byContradiction
    intro no
    have r1 : r.Rim p i j :=
      ⟨f.first.1,f.last.1,f.bound,f.leftmost,fun _ a b e => no ⟨_,a,b,e⟩⟩
    exact (d.rim_blocked r1 f.step.toBranch s t l (by omega) u).1 (f.clear d.toCore)
  obtain ⟨k,a,b,w⟩ := z
  refine ⟨k,a,b,w.resolve_left (by omega),?_⟩
  apply Classical.byContradiction
  exact fun no => f.late k a b ⟨w,fun h c v y => no ⟨h,c,v,y⟩⟩

#print axioms Residual.first_cut
#print axioms FirstCut.escapes

end Morgan.Bank.Road
