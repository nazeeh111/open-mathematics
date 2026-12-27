import NearArm
import RimTrack

/-! When the parent precedes or follows all its children, at least one
ordinary visit on the zero side has two children for its endpoints. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y z : Nat}

def Outlying (r : Road) (p : Nat) :=
  (∀ i, i<r.len → r.transit p i → p<i) ∨
  (∀ i, i<r.len → r.transit p i → i<p)

theorem Twig.rim (t : r.Twig p) : ∃ x y, r.Rim p x y := by
  obtain ⟨x,v,e⟩ := pick_first (r.touch p) ⟨p,.inl rfl⟩
  obtain ⟨y,b,w,a⟩ := last_before (r.touch p) (n:=r.len) ⟨p,t.within,.inl rfl⟩
  exact ⟨x,y,v,w,b,e,fun k l u h => Nat.not_le_of_gt l (a k u h)⟩

theorem Rim.bounds (f : r.Rim p x y) (b : k<r.len) (t : r.touch p k) : x≤k ∧ k≤y :=
  ⟨Nat.le_of_not_gt fun e => f.left k e t, Nat.le_of_not_gt fun e => f.right k e b t⟩

theorem Rim.outside (f : r.Rim p x y) (t : r.Twig p) (h : r.Outlying p) :
    x=p ∨ y=p := by
  have u := (f.bounds t.within (.inl rfl)).1
  have l := t.within
  rcases h with h|h
  · rcases f.first with e|e
    · exact .inl e.symm
    have := h x (by omega) e;omega
  rcases f.last with e|e
  · exact .inr e.symm
  have := h y f.bound e
  have := (f.bounds l (.inl rfl)).2
  omega

theorem Rim.near (f : r.Rim p x y) (t : r.NearArm p m) (c : r.Core) :
    r.slot p m x x ∧ r.slot p m y (y+1) := by
  have l := (f.bounds t.within (.inl rfl)).1
  have u := t.within
  have b := f.bound
  have z := t.toTwig.still c (Nat.zero_le x) (fun k _ v q => f.left k v q.hit)
  have w := t.toTwig.still c (show y+1≤r.len from b)
    (fun k a d q => f.right k a d q.hit)
  exact ⟨(t.zero x x (by omega) f.first (.inl rfl)).mp (z.symm.trans (wind_zero _ _)),
    (t.zero y _ b f.last (.inr rfl)).mp (w.trans (wind_end t.within))⟩

theorem Rim.inner (f : r.Rim p x y) (t : r.NearArm p m) (c : r.Core)
    (v : r.Passage p m i j) : x<i ∧ j<y := by
  have l := v.lt
  have u := v.last
  obtain ⟨z,w⟩ := f.near t c
  have a := (f.bounds (by omega : i<r.len) v.firstHit).1
  have b := (f.bounds u v.lastHit).2
  have ne : x≠i := by
    rintro rfl
    have := z.unique v.left t.toTwig c.good t.arm (by omega) (.inl rfl) (.inr rfl)
    omega
  have nq : j≠y := by
    rintro rfl
    have := w.unique v.right t.toTwig c.good t.arm u (.inr rfl) (.inl rfl)
    omega
  omega

theorem Rim.link (f : r.Rim p x y) (t : r.NearArm p m) (c : r.Core)
    (h : r.Outlying p) (l : x<k) (u : k<y) (w : r.transit p k) :
    ∃ i j, r.InsidePass p m i j ∧ (i=k ∨ j=k) := by
  obtain ⟨i,j,s,e⟩ := t.local_pass c l u f.bound f.first f.last w
  have q := f.inner t c s
  have v := f.outside t.toTwig h
  have := s.lt
  exact ⟨i,j,⟨s,s.firstHit.resolve_left (by omega),s.lastHit.resolve_left (by omega)⟩,e⟩

theorem Rim.visit (f : r.Rim p x y) (t : r.NearArm p m) (c : r.Core)
    (h : r.Outlying p) (no : ∀ i j, ¬r.Only i j) :
    ∃ i j, r.InsidePass p m i j := by
  obtain ⟨k,l,w⟩ := t.some
  have ex : ∃ i, x<i ∧ i<y ∧ r.transit p i := by
    apply Classical.byContradiction
    intro z
    apply no p k
    refine ⟨t.within,l,t.pulse,w,?_⟩
    intro i b d
    have q := f.bounds l (.inr w)
    have v := f.bounds b (.inr d)
    have v1 := f.outside t.toTwig h
    have ne := w.diff
    have ni := d.diff
    have u : ¬(x<k ∧ k<y) := fun e => z ⟨k,e.1,e.2,w⟩
    have a : ¬(x<i ∧ i<y) := fun e => z ⟨i,e.1,e.2,d⟩
    omega
  obtain ⟨i,a,b,d⟩ := ex
  obtain ⟨i,j,v,_⟩ := f.link t c h a b d
  exact ⟨i,j,v⟩

#print axioms Rim.visit

end Morgan.Bank.Road
