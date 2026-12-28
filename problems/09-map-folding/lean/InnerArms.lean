import WindowEnds

/-! Locating the second arm is enough to delete the terminal steps.
The common arm of two negative children is treated in the same
way as the arm of a positive end. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y l m : Nat}

theorem PrimitivePath.interior (c : r.PrimitivePath)
    (e : r.EqualWind x y) (l : 0<x) (u : x<r.len) (b : r.external y) :
    False := by
  have := c.on_edge (Nat.le_of_lt u) (e.trans b.at_zero)
  omega

theorem PrimitivePath.inside_eq (c : r.PrimitivePath) :
    r.EqualWind 1 (r.len-1) := by
  have h := c.bound
  have z := c.ends.1
  have m : r.len-1<r.len := by omega
  have k : limb (r.len-1) (r.len-1) := .inl rfl
  rcases c.ends_pair with p|p|⟨i,l,t,_,a,b,_⟩
  · obtain ⟨y,w,q⟩ := p.2.1.1.1.both (show limb 0 1 from .inr rfl)
    have d : r.Door 0 (r.len-1) 1 y := ⟨z,m,c.first,p.2.1.1,.inr rfl,w,q⟩
    have e := d.same_outer c (c.first.symm.trans p.1)
      (p.2.1.negative c.good z c.first m w)
    have v : y≠r.len := fun r1 => c.interior e.symm (by omega) h (.inr r1)
    rw [show r.len-1=y by unfold limb at w;omega]
    exact e.symm
  · obtain ⟨y,w,q⟩ := p.2.1.1.1.both k
    have d : r.Door (r.len-1) 0 (r.len-1) y := ⟨m,z,c.ends.2,p.2.1.1,k,w,q⟩
    have e := d.same_outer c p.1 (p.2.1.negative c.good m c.ends.2 z w)
    have v : y≠0 := fun r1 => c.interior e.symm (by omega) m (.inl r1)
    rw [show y=1 by unfold limb at w;omega] at e
    exact e
  obtain ⟨x,e,q⟩ := a.1.1.covered (b:=1) (.inr rfl)
  obtain ⟨y,w,f⟩ := b.1.1.both e
  have d : r.Door i 0 x 1 := ⟨l,z,t,a.1,e,.inr rfl,q⟩
  have g : r.Door i (r.len-1) x y := ⟨l,m,t,b.1,e,w,f⟩
  have t1 := d.same_child g c (a.negative c.good l t z d.foot) (b.negative c.good l t m w)
  have v : y≠r.len := fun r1 => c.interior t1 (by omega) h (.inr r1)
  rw [show r.len-1=y by unfold limb at w;omega]
  exact t1

theorem PrimitiveWindow.inset (w : r.PrimitiveWindow i j) (c : r.Core) :
    r.EqualOn i j (i+1) j := by
  have e := (w.path c).inside_eq
  have u := w.lt
  intro k l b s
  have a := Nat.add_sub_of_le l
  have t : (r.sectionAt i (j+1)).straight (k-i) := by
    change r.straight (i+(k-i))
    rwa [a]
  have d : k-i<(r.sectionAt i (j+1)).len := by rw [section_size]; omega
  have f := e _ d t
  rw [w.wind c.active d t,w.wind c.active d t,a,section_size,
    show i+(j+1-i-1)=j by omega] at f
  omega

#print axioms PrimitiveWindow.inset
end Morgan.Bank.Road
