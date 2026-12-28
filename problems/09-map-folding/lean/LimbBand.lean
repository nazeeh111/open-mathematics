import TransitArms

/-! Columns strictly between the matched arms of a step and its
immediate descendant are paired, on that page, by turns. -/
namespace Morgan.Bank.Road
open Arches

def sandwich (r : Road) (a b k : Nat) := r.contains a k ∧ r.contains k b

structure Door (r : Road) (i j a b : Nat) : Prop where
  upper : i<r.len
  lower : j<r.len
  mark : r.straight i
  next : r.Direct i j
  start : limb i a
  foot : limb j b
  nested : r.contains a b

variable {r : Road} {i j a b k x : Nat}

theorem Door.off (d : r.Door i j a b) (g : r.Good)
    (l : k<r.len) (p : i%2=k%2) (v : limb k x) (t : r.sandwich a b x) :
    r.clearOf k i ∧ j≠k := by
  have q := (g.separated d.upper).mp d.mark
  have w := d.next.1
  have z := (g.separated d.lower).mp (g.child d.upper d.lower d.mark w.2)
  have f := d.start
  have h := d.foot
  have u := g.order (v.bound l)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro rfl
    have e := t.1
    unfold Below at q
    rcases f with rfl|rfl <;> rcases v with rfl|rfl <;> unfold contains at e <;> omega
  · intro e
    exact d.next.2 k l e (g.thread d.upper d.lower l d.mark w f v h t.1 t.2 p
      (g.child d.upper l d.mark e.2))
  rintro rfl
  have e := t.2
  have u2 := g.order (d.foot.bound d.lower)
  unfold Below at z
  rcases h with rfl|rfl <;> rcases v with rfl|rfl <;> unfold contains at e <;> omega

theorem Door.keep (d : r.Door i j a b) (g : r.Good) (l : k<r.len)
    (p : i%2=k%2) (c : r.clearOf k i) (e : j≠k)
    (v : r.contains a k) (w : r.contains a (k+1)) :
    r.contains k b ↔ r.contains (k+1) b := by
  have z (q : Bool) :
      ¬inside (r.wall k q) (r.wall (k+1) q) (r.wall b false) := by
    have n := g.openBand (a:=q) d.upper l d.mark p c
    have h := g.faceTogether (a:=q) (b:=false) d.upper d.lower l d.mark p c (.inr d.next.1)
    have x : Apart (r.wall k q) (r.wall (k+1) q) (r.wall a false) (r.wall b false) := by
      have m := d.start
      have u := d.foot
      rcases m with rfl|rfl <;> rcases u with rfl|rfl
      · exact h.1
      · exact h.2
      · exact (n false false).symm.trans h.1
      exact (n false false).symm.trans h.2
    have t := within_wall v q
    have f := within_wall w q
    intro y
    have r1 := x.mpr y
    unfold lo hi at t f
    unfold inside at r1
    omega
  have m := d.foot.bound d.lower
  have y := (d.next.1.1.symm.trans p).symm
  have x := limb.disjoint (a:=k) (.inl rfl) d.foot y (Ne.symm e)
  have h := limb.disjoint (a:=k+1) (.inr rfl) d.foot y (Ne.symm e)
  rw [← through_wall (a:=false) g (by omega) m x,← through_wall (a:=false) g l m h]
  have w1 := z false
  have w2 := z true
  have m1 := g.ne (a:=false) (b:=false) (by omega) m (.inl x)
  have m2 := g.ne (a:=false) (b:=false) l m (.inl h)
  have m3 := g.ne (a:=true) (b:=false) (by omega) m (.inl x)
  have m4 := g.ne (a:=true) (b:=false) l m (.inl h)
  simp only [Nat.succ_eq_add_one,inside] at *
  omega

theorem Door.turn (d : r.Door i j a b) (g : r.Good)
    (l : k<r.len) (p : i%2=k%2) (v : limb k x) (t : r.sandwich a b x) :
    r.sandwich a b k ∧ r.sandwich a b (k+1) ∧ ¬r.straight k := by
  obtain ⟨c,e⟩ := d.off g l p v t
  have w := g.uniform d.upper l d.mark p c d.start
  have h : r.contains a k ∧ r.contains a (k+1) := by
    rcases v with rfl|rfl
    · exact ⟨t.1,w.mp t.1⟩
    exact ⟨w.mpr t.1,t.1⟩
  have y := d.keep g l p c e h.1 h.2
  have z : r.contains k b ∧ r.contains (k+1) b := by
    rcases v with rfl|rfl
    · exact ⟨t.2,y.mp t.2⟩
    exact ⟨y.mpr t.2,t.2⟩
  exact ⟨⟨h.1,z.1⟩,⟨h.2,z.2⟩,fun s => no_both ((g.separated l).mp s)
    (g.order (d.foot.bound d.lower)) z.1 z.2⟩

end Morgan.Bank.Road
