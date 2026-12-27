import SideReduction

/-! Follow the rank interval between the two exposed X walls.
Inside each arm of a strict descendant of the terminal family,
membership in the interval is constant. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y q u v : Nat}

theorem Core.terminal_arm (c : r.Core) : ∃ p m, r.Roof p m ∧ r.EndFamily p := by
  have b := c.ends.1
  have u : r.len-1<r.len := by omega
  have l : limb (r.len-1) r.len := .inr (by omega)
  rcases c.ends_pair with p|p|⟨k,w,s,n,x,y,h1⟩
  · have d : r.Coupled 0 (r.len-1) := ⟨b,u,c.first,p⟩
    have e := (d.reverse c.good c.active).1
    rw [Nat.sub_add_cancel b] at e
    exact ⟨0,0,⟨b,c.first,.inl rfl,.inl ⟨rfl,rfl⟩,
      .inr ⟨b,u,c.first,p.2.1.1,.inl rfl,l,e⟩⟩,b,c.first,.inl ⟨rfl,p⟩⟩
  · have d : r.Coupled (r.len-1) 0 := ⟨u,b,c.ends.2,p⟩
    have e := (d.reverse c.good c.active).2
    rw [Nat.sub_add_cancel b] at e
    exact ⟨r.len-1,r.len,⟨u,c.ends.2,l,
      .inr ⟨u,b,c.ends.2,p.2.1.1,l,.inl rfl,e⟩,.inl ⟨rfl,rfl⟩⟩,u,c.ends.2,.inr (.inl ⟨rfl,p⟩)⟩
  obtain ⟨a,e,f⟩ := x.1.1.covered (b:=0) (.inl rfl)
  have m : r.Door k 0 a 0 := ⟨w,b,s,x.1,e,.inl rfl,f⟩
  obtain ⟨t,g,h⟩ := y.1.1.both e
  have q : r.Door k (r.len-1) a t := ⟨w,u,s,y.1,e,g,h⟩
  have j := c.on_edge (g.bound u) (q.shared m c (y.negative c.good w s u g) x.2)
  have d := c.bound
  have r1 : t=r.len := by unfold limb at g;omega

  subst t
  exact ⟨k,a,⟨w,s,e,.inr m,.inr q⟩,w,s,.inr (.inr ⟨n,x,y,h1⟩)⟩

theorem AtArm.upper (d : r.AtArm p m i x) (l : r.Good) (b : k<r.len)
    (s : r.straight k) (a : limb k y) (f : p%2=k%2)
    (t : r.contains y x) : y=m ∨ r.contains y m := by
  rcases d with ⟨_,rfl⟩|d
  · exact .inr t
  by_cases e : y=m
  · exact .inl e
  right
  apply Classical.byContradiction
  intro z
  have u := l.chain (d.start.bound d.upper) (a.bound b) (d.foot.bound d.lower)
    d.nested t e z
  exact (d.turn l b f a ⟨u,t⟩).2.2 s

theorem AtArm.outside_child (d : r.AtArm p m i x) (g : r.Good)
    (h : r.Branch p) (m1 : limb p m) (t : r.transit p k) (l : k<r.len)
    (a : limb k y) : ¬r.contains y x := by
  intro e
  obtain ⟨u,b,w⟩ := t.covered a
  have v : r.contains u m := by
    rcases d.upper g l (g.child h.within l h.pulse t.2) a t.1 e with eq|z
    · rwa [← eq]
    exact w.trans z
  have z := (g.separated h.within).mp h.pulse
  have r1 := g.order (i:=p) (Nat.le_of_lt h.within)
  have r2 := g.order (i:=p+1) h.within
  unfold contains at v
  unfold limb at b m1
  unfold Below at z
  rcases b with rfl|rfl <;> rcases m1 with rfl|rfl <;> omega

def mask (r : Road) (x : Nat) :=
  bit (r.wall x false) (r.wall 0 false) - bit (r.wall x false) (r.wall r.len false)

theorem shift_mask (r : Road) (k : Nat) :
    r.shiftTerm 0 r.len k=r.chart.side k*r.mask k := by
  unfold shiftTerm rowTerm mask
  rw [Int.mul_sub]

theorem Roof.inner_wall (h : r.Roof p m) (g : r.Good)
    (t : r.transit p k) (l : k<r.len) (a : limb k y)
    (w : r.contains y x) : r.mask x =
      bit (r.wall y true) (r.wall 0 false) - bit (r.wall y true) (r.wall r.len false) := by
  have b : r.Branch p := ⟨h.within,h.pulse⟩
  have v := within_wall w false
  have q (z : Nat) (u : z≤r.len) (f : ¬r.contains y z) :
      bit (r.wall x false) (r.wall z false)=bit (r.wall y true) (r.wall z false) := by
    have ne := g.ne (a:=true) (b:=false) (a.bound l) u (.inr (by decide))
    by_cases e : y=z
    · subst z
      unfold lo hi at v
      unfold bit
      split <;> split <;> omega
    have n := mt (through_wall (a:=false) g (a.bound l) u e).mp f
    unfold lo hi at v
    unfold inside at n
    unfold bit
    split <;> split <;> omega
  rw [mask,q 0 (Nat.zero_le _) (h.left.outside_child g b h.wing t l a),
    q r.len (Nat.le_refl _) (h.right.outside_child g b h.wing t l a)]

#print axioms Roof.inner_wall

end Morgan.Bank.Road
