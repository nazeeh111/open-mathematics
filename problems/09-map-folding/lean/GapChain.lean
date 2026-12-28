import PairedGaps

/-! A shortest counterexample forces a long chain on one page.
The two neighbors of its middle excursion lie on the same
side of the final branch in the order of the input. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q m x y : Nat}

theorem ByGap.same (a : r.ByGap p x) (b : r.ByGap p y) (t : r.Twig p)
    (c : r.Core) (s : r.Tip i) (l : y<r.len) (u : x<p) (v : p<y) : False := by
  cases f : r.dir p
  · have h := a.2.2 f
    have g := b.2.2 f
    rcases h with ⟨_,_⟩|⟨_,h⟩
    · omega
    rcases g with ⟨_,g⟩|⟨_,_⟩
    · have := g i s
      have := h i s
      omega
    omega
  have e1 : r.wind (x+1) p=r.wind p p := t.still c u (by
    intro k h1 h2 w
    have g := w.resolve_left (by rintro ⟨n,_⟩;omega)
    have h3 := (a.1 k (t.leaves k (by omega) g)).mp h2
    omega)
  have e2 : r.wind (p+1) p=r.wind y p := t.still c v (by
    intro k h1 h2 w
    have g := w.resolve_left (by rintro ⟨n,_⟩;omega)
    have h3 := (b.1 k (t.leaves k (by omega) g)).mpr h2
    omega)
  exact t.not_beyond c ⟨fun h => (a.2.1 f).2 (e1.trans h),
    fun h => (b.2.1 f).1 (e2.symm.trans h)⟩

structure GapChain (r : Road) (e x q k y p i j : Nat) : Prop extends r.HitPair e p i j q k where
  edge : e=0 ∨ e=r.len-1
  top : r.OuterBranch e
  twig : r.Twig p
  boundX : x<r.len
  boundY : y<r.len
  ex : r.transit e x
  xq : r.transit x q
  ky : r.transit k y
  yp : r.transit y p
  xsign : r.dir x=r.dir p
  ysign : r.dir y≠r.dir p
  xgap : r.ByGap p x
  ygap : r.ByGap p y
  side : x<p ↔ y<p
  inside : ∃ m, r.FarArm p m ∧ r.InsidePass p m i j ∧ r.freePair i j
  both : r.Beyond p q ∧ r.Beyond p k

theorem Residual.obstruction (d : r.Residual) :
    ∃ e x q k y p i j, r.GapChain e x q k y p i j := by
  obtain ⟨e,f⟩ := d.toCore.first_path
  obtain ⟨p,t,h⟩ := d.good.descend f.top.within f.top.pulse f.top.nonleaf
  obtain ⟨m,i,j,q,k,w,v,o,z,a,b⟩ := d.far_link f.top t h
  have s := t.leaves j v.last v.out
  obtain ⟨x,l,r1,r2,r3,g⟩ := z.before d.toCore t f.top f.edge s a
  obtain ⟨y,u,s1,s2,s3,n⟩ := z.after d.toCore t s b
  refine ⟨e,x,q,k,y,p,i,j,z,f.edge,f.top,t,l,u,r1,r2,s1,s2,r3,s3,g,n,?_,⟨m,w,v,o⟩,a,b⟩
  have h1 := (r2.trans z.above).diff
  have h2 := s2.diff
  exact ⟨fun w => Nat.lt_of_not_ge fun z1 => g.same n t d.toCore s u w (by omega),
    fun w => Nat.lt_of_not_ge fun z1 => n.same g t d.toCore s l w (by omega)⟩

#print axioms Residual.obstruction

end Morgan.Bank.Road
