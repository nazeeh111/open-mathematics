import MaskTotals
import NearEar

/-! Both arms have a physical leaf shortcut if a positive parent stands
before or after all its children. The signed terminal count replaces an
unjustified assumption that a physical closure of the strip is possible. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m x y : Nat}

theorem NearArm.pair (t : r.NearArm p m) (c : r.Core) (o : r.Outlying p)
    (w : ∀ i j, ¬r.Only i j) :
    ∃ i j, r.InsidePass p m i j ∧ r.freePair i j := by
  obtain ⟨x,y,d⟩ := t.toTwig.rim
  obtain ⟨i,j,v⟩ := d.visit t c o w
  exact d.ear o t c (fun i j f => f.closed_track t.toTwig c t.arm) v

theorem Twig.both_visits (t : r.Twig p) (c : r.Core) (a : r.dir p=true)
    (o : r.Outlying p) (w : ∀ i j, ¬r.Only i j) (b : limb p m) :
    ∃ i j, r.InsidePass p m i j ∧ r.freePair i j := by
  obtain ⟨x,f⟩ := t.far c
  obtain ⟨y,h⟩ := t.near c a
  have z : x≠y := by
    intro e
    subst y
    have v := (f.activeSide p x t.within (.inl ⟨rfl,a⟩) f.arm).mpr (.inl ⟨rfl,rfl⟩)
    exact v ((h.zero p x t.within (.inl rfl) f.arm).mpr (.inl ⟨rfl,rfl⟩))
  have dich : m=x ∨ m=y := by
    have f1 := f.arm
    have h1 := h.arm
    unfold limb at b f1 h1
    omega
  rcases dich with e|e
  · subst m
    have d := f.covered c
    obtain ⟨i,j,v⟩ := d.pair t c.good f.arm w
    exact v.ear t c.good f.arm d
  subst m
  exact h.pair c o w

theorem limb.mate (b : limb p m) : ∃ z, limb p z ∧ z≠m := by
  rcases b with rfl|rfl
  · exact ⟨_,.inr rfl,by omega⟩
  exact ⟨_,.inl rfl,by omega⟩

theorem opposite_arm (c : r.Core) (t : r.Twig p) (w : r.transit p i)
    (l : i<r.len) (a : limb p m) (b : limb p x) (n : x≠m)
    (d : limb i y) (e : limb i z) (q : y≠z) (f : r.slot p m i y) :
    r.contains x z := by
  obtain ⟨k,v,u⟩ := w.covered e
  by_cases h : k=x
  · rwa [← h]
  have eq : k=m := by unfold limb at a b v;omega
  subst k
  exact (q (f.unique (.inr ⟨w,u⟩) t c.good a l d e)).elim

theorem InsidePass.other_side (v : r.InsidePass p m i j) (c : r.Core)
    (t : r.Twig p) (a : limb p m) (b : limb p x) (n : x≠m) :
    r.contains x i ∧ r.contains x (j+1) :=
  ⟨opposite_arm c t v.into (Nat.lt_trans v.lt v.last) a b n
    (.inr rfl) (.inl rfl) (by omega) v.left,
   opposite_arm c t v.out v.last a b n (.inl rfl) (.inr rfl) (by omega) v.right⟩

#print axioms Twig.both_visits
#print axioms InsidePass.other_side

end Morgan.Bank.Road
