import PortRise

/-! The two ends lie under a common arm of an even pulse. On each end this arm is the end column itself or is separated from it by turn pairs only. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

def AtArm (r : Road) (k z i j : Nat) :=
  (i=k ∧ j=z) ∨ r.Door k i z j

structure Roof (r : Road) (k z : Nat) : Prop where
  within : k<r.len
  pulse : r.straight k
  wing : limb k z
  left : r.AtArm k z 0 0
  right : r.AtArm k z (r.len-1) r.len

theorem AtArm.path {x : Nat} (h : r.AtArm k z i x) : r.touch k i := by
  rcases h with ⟨l,_⟩|d
  · exact .inl l.symm
  exact .inr d.next.1

theorem AtArm.page {x : Nat} (h : r.AtArm k z i x) : k%2=i%2 :=
  h.path.elim (fun l => congrArg (· % 2) l) (fun w => w.1)

theorem Roof.even (h : r.Roof k z) : k%2=0 := h.left.page

theorem Core.roof (c : r.Core) : ∃ k z, r.Roof k z := by
  have b := c.ends.1
  have u : r.len-1<r.len := by omega
  have l : limb (r.len-1) r.len := .inr (by omega)
  rcases c.ends_pair with p|p|⟨k,w,s,_,x,y,_⟩
  · have d : r.Coupled 0 (r.len-1) := ⟨b,u,c.first,p⟩
    have e := (d.reverse c.good c.active).1
    rw [Nat.sub_add_cancel b] at e
    exact ⟨0,0,b,c.first,.inl rfl,.inl ⟨rfl,rfl⟩,
      .inr ⟨b,u,c.first,p.2.1.1,.inl rfl,l,e⟩⟩
  · have d : r.Coupled (r.len-1) 0 := ⟨u,b,c.ends.2,p⟩
    have e := (d.reverse c.good c.active).2
    rw [Nat.sub_add_cancel b] at e
    exact ⟨r.len-1,r.len,u,c.ends.2,l,
      .inr ⟨u,b,c.ends.2,p.2.1.1,l,.inl rfl,e⟩,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨a,e,f⟩ := x.1.1.covered (b:=0) (.inl rfl)
  have m : r.Door k 0 a 0 := ⟨w,b,s,x.1,e,.inl rfl,f⟩
  obtain ⟨t,g,h⟩ := y.1.1.both e
  have q : r.Door k (r.len-1) a t := ⟨w,u,s,y.1,e,g,h⟩
  have j := c.on_edge (g.bound u) (q.shared m c (y.negative c.good w s u g) x.2)
  have d := c.bound
  have r1 : t=r.len := by unfold limb at g;omega
  subst t
  exact ⟨k,a,w,s,e,.inr m,.inr q⟩

theorem Core.odd (c : r.Core) : r.len%2=1 := by
  obtain ⟨k,z,h⟩ := c.roof
  have := h.even
  have := h.right.page
  have := c.bound
  omega

theorem AtArm.detect {x : Nat} (d : r.AtArm k z i x) (g : r.Good)
    (l : j+1<r.len) (p : k%2=j%2) (s : r.straight j) (n : j+1≠x) :
    r.contains (j+1) x ↔ (r.contains (j+1) z ∨ j+1=z) := by
  rcases d with ⟨_,rfl⟩|d
  · simp [n]
  have q := d.nested
  constructor
  · intro e
    by_cases u : j+1=z
    · exact .inr u
    left
    apply Classical.byContradiction
    intro f
    have w := g.chain (d.start.bound d.upper) (Nat.le_of_lt l) (d.foot.bound d.lower) q e u f
    exact (d.turn g (by omega : j<r.len) p (.inr rfl) ⟨w,e⟩).2.2 s
  rintro (t|t)
  · exact t.trans q
  rwa [t]

theorem Core.right_ends (c : r.Core) (l : i+1<r.len) (s : r.straight i)
    (p : i%2=0) : r.contains (i+1) 0 ↔ r.contains (i+1) r.len := by
  obtain ⟨k,z,h⟩ := c.roof
  have w := h.even.trans p.symm
  exact (h.left.detect c.good l w s (by omega)).trans (h.right.detect c.good l w s (by omega)).symm

theorem Core.row_apart (c : r.Core) (l : i<r.len) (p : i%2=0) (q : ¬r.straight i)
    (a b : Bool) :
    Apart (r.wall i a) (r.wall (i+1) a) (r.wall 0 b) (r.wall r.len b) := by
  obtain ⟨k,z,h⟩ := c.roof
  have d := h.within
  have e := h.pulse
  have t := h.even.trans p.symm
  have f : r.clearOf i k := ⟨fun w => q (w.symm ▸ e),
    fun w => q (c.good.child d l e w.2)⟩
  have u := c.ends.1
  have r1 := (c.good.faceTogether (a:=a) (b:=b) d u l e t f h.left.path).1
  have r2 := (c.good.faceTogether (a:=a) (b:=b) d (by omega : r.len-1<r.len) l e t f h.right.path).2
  rw [Nat.sub_add_cancel u] at r2
  exact r1.symm.trans r2

#print axioms Core.row_apart

end Morgan.Bank.Road
