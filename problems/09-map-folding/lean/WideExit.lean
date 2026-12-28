import RimExposure
import DeepPressure
import PositiveCuts

/-! In a failed nonzero-side visit the obstructing exit reaches
strictly outside the entire contact list in both directions.
Here the positive parent can be anywhere in the forest. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q h m x y : Nat}

structure WideExit (r : Road) (p x y h : Nat) : Prop extends r.LastInside p x h where
  old : ∃ u, u<x ∧ r.transit h u
  later : ∃ v, y<v ∧ v<r.len ∧ r.transit h v
  leaves : ∃ b, r.Escape p h b
  neg : r.dir h=false
  gap : r.SameGap p h
  afterFirst : x<h
  beforeLast : h<y

theorem LastInside.wide (a : r.LastInside p x h) (c : r.Core)
    (t : r.NearArm p m) (b : r.Rim p x y) : r.WideExit p x y h := by
  obtain ⟨v,z⟩ := a.exit c (fun _ l w => (b.inside t.toTwig c l w).1)
  have f := z.sign t.toTwig c t.pos
  obtain ⟨d1,d2⟩ := b.straddles t c a.bound a.mark a.live a.value
  have pos := b.inside t.toTwig c a.bound a.live
  exact ⟨a,d1,d2,⟨v,z⟩,f,(z.negative t.toTwig c f).2.2,pos.1,pos.2⟩

theorem InsidePass.wide_exit (v : r.InsidePass p m i j) (d : r.Residual)
    (f : r.FarArm p m) (q : r.freePair i j) (s : r.dir p=true)
    (b : r.Rim p x y) :
    ∃ k h, i<k ∧ k<j ∧ r.straight k ∧ r.dir k=true ∧ r.wind x k≠0 ∧
      r.transit k h ∧ r.WideExit p x y h := by
  have t := f.toTwig
  have c := d.toCore
  obtain ⟨u,w⟩ := t.near c s
  obtain ⟨k,l,r1,a,g,n⟩ := v.pressure d t f.arm w.arm q
  have m1 := Nat.lt_trans r1 v.last
  have live : r.Beyond p k := ⟨v.beyond f c l (by omega),v.beyond f c (by omega) r1⟩
  have z : r.wind x k≠0 := by rw [(b.extreme_wind w c).1 _ m1 a];exact n
  obtain ⟨h,d1,d2⟩ := c.last_inside m1 a live z
  have f1 := d2.wide c w b
  have ne : k≠h := by rintro rfl;exact Bool.noConfusion (g.symm.trans f1.neg)
  exact ⟨k,h,l,r1,a,g,z,d1.resolve_left ne,f1⟩

theorem Residual.all_wide (d : r.Residual) (t : r.Twig p) (s : r.dir p=true)
    (b : r.Rim p x y) : ∃ h, r.WideExit p x y h := by
  obtain ⟨_,_,_,f,v,q,_⟩ := d.route t
  obtain ⟨_,h,_,_,_,_,_,_,z⟩ := v.wide_exit d f q s b
  exact ⟨h,z⟩

#print axioms InsidePass.wide_exit
#print axioms Residual.all_wide

end Morgan.Bank.Road
