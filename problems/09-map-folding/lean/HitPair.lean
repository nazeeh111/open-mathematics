import EitherArm

/-! The obstruction within a visit consists of at least two
consecutive vertices of the ancestor chain. They lie in the same
interval between leaves. The upper vertex cannot be the end itself. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q m x y : Nat}

structure HitPair (r : Road) (e p i j q k : Nat) : Prop where
  qleft : i<q
  qright : q<j
  kleft : i<k
  kright : k<j
  qmark : r.straight q
  kmark : r.straight k
  qsign : r.dir q=false
  ksign : r.dir k=true
  start : r.transit e q
  link : r.Direct q k
  finish : r.transit k p

theorem MarkBetween.pair (b : r.MarkBetween e p i j) (c : r.Core)
    (u : r.OuterBranch e) (v : r.Tip i) (w : r.Tip j) :
    ∃ q k, r.HitPair e p i j q k := by
  obtain ⟨k,l,h,f,g,y,t⟩ := b
  obtain ⟨q,m,s,d⟩ := c.good.parent u.within u.pulse y
  obtain ⟨a,a1,a2⟩ := c.inner_positive v w l h g m s d
  have ne : e≠q := by
    have := u.outside i j v w
    omega
  have := w.within
  exact ⟨q,k,a1,a2,l,h,s,f,a,g,
    d.move_up c m s (by omega) u.within u.pulse ne y,d,t⟩

theorem InsidePass.on_branch (v : r.InsidePass p m i j) (d : r.Residual)
    (t : r.Twig p) (a : limb p m) (f : r.freePair i j) (u : r.OuterBranch e)
    (h : r.touch e p) : ∃ q k, r.HitPair e p i j q k :=
  (v.on_chain d t a f u h).pair d.toCore u
    (t.leaves i (Nat.lt_trans v.lt v.last) v.into) (t.leaves j v.last v.out)

theorem HitPair.gap (z : r.HitPair e p i j q k) (c : r.Core)
    (s : r.Tip j) (t : r.Tip x) : x<q ↔ x<k := by
  have y := z.qright
  have w := z.kright
  have := s.within
  exact ⟨fun l => (c.inner_child t s l y z.qmark z.qsign (by omega) z.link).2.1,
    fun l => (c.inner_positive t s l w z.ksign (by omega) z.qmark z.link).2.1⟩

theorem HitPair.above (z : r.HitPair e p i j q k) : r.transit q p :=
  z.link.1.trans z.finish

theorem Residual.far_link (d : r.Residual) (u : r.OuterBranch e)
    (t : r.Twig p) (h : r.touch e p) :
    ∃ m i j q k, r.FarArm p m ∧ r.InsidePass p m i j ∧ r.freePair i j ∧
      r.HitPair e p i j q k ∧ r.Beyond p q ∧ r.Beyond p k := by
  obtain ⟨m,i,j,f,v,z,_⟩ := d.route t
  obtain ⟨q,k,w⟩ := v.on_branch d t f.arm z u h
  have c := d.toCore
  have l := w.qleft
  have r1 := w.qright
  have b := w.kleft
  have r2 := w.kright
  exact ⟨m,i,j,q,k,f,v,z,w,⟨v.beyond f c l (by omega),v.beyond f c (by omega) r1⟩,
    v.beyond f c b (by omega),v.beyond f c (by omega) r2⟩

#print axioms Residual.far_link

end Morgan.Bank.Road
