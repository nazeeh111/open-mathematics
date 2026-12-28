import RepeatedSide

/-! Every positive step contributes a repeated lower value on its
distinguished side. If its own lower value is unique, the aligned
arm of its parent lies in the same run. The other arm then has a
repeated value. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}

variable {p m x y u v : Nat}

theorem InRun.same_flux (a : r.InRun x y) (f : r.Fan p) (c : r.Core)
    (l : x≤r.len) (b : y≤r.len) : r.flux p x=r.flux p y :=
  f.equal c l b (a.move_wind c.good l b)

theorem OuterArm.live (t : r.OuterArm p m) : r.flux p m≠0 :=
  (t.side p m t.within (.inl rfl) t.arm).mpr (.inl ⟨rfl,rfl⟩)

theorem OuterArm.other (t : r.OuterArm p m) (h : limb p y) (q : y≠m) :
    r.flux p y=0 := by
  apply Classical.byContradiction
  intro e
  have s := (t.side p y t.within (.inl rfl) h).mp e
  exact q (s.resolve_right (fun v => no_self _ _ v.1)).2.symm

theorem parent_flux (w : r.transit k p) (u : limb k x) (v : limb k y) :
    r.flux p x=r.flux p y := by
  have d : ¬r.inFan p k := fun a =>
    no_self _ _ (w.trans (a.resolve_left (Ne.symm w.diff)).1)
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    first | rfl | exact flux_still d | exact (flux_still d).symm

def nextTo (r : Road) (p m y : Nat) :=
  y=m ∨ ∃ k x, k<r.len ∧ r.Direct k p ∧ r.InRun m x ∧ limb k x ∧ limb k y

theorem OuterArm.repetition (t : r.OuterArm p m) (c : r.Core) :
    ∃ y, y≤r.len ∧ r.flux p y≠0 ∧ r.nextTo p m y ∧ r.Repeated y := by
  have a := t.arm
  have b := a.bound t.within
  have v := t.live
  by_cases h : r.Repeated m
  · exact ⟨m,b,v,.inl rfl,h⟩
  obtain ⟨z,e,g⟩ : ∃ z, limb p z ∧ z≠m := by
    by_cases d : m=p
    · exact ⟨p+1,.inr rfl,by omega⟩
    exact ⟨p,.inl rfl,Ne.symm d⟩
  have off := t.other e g
  by_cases q : ∃ k, k<r.len ∧ r.straight k ∧ r.transit k p
  · obtain ⟨j,l,s,r1⟩ := q
    obtain ⟨k,o,w,d⟩ := c.good.parent l s r1
    obtain ⟨x,u,l1⟩ := d.1.covered a
    have door : r.Door k p x m := ⟨o,t.within,w,d,u,a,l1⟩
    have same : r.InRun m x :=
      Classical.byContradiction (fun n => h (door.to_positive c t.positive n))
    obtain ⟨y,h1,h2⟩ := d.1.covered e
    have n : r.Door k p y z := ⟨o,t.within,w,d,h1,e,h2⟩
    have z1 := (same.same_flux t.toFan c b (u.bound o)).trans
      (parent_flux d.1 u h1)
    have live : r.flux p y≠0 := by rwa [← z1]
    have ny : r.dir k=false := by
      have y0 := t.toFan.door c n
      rw [e.constant t.pulse,t.positive,h1.constant w] at y0
      cases h0 : r.dir k
      · rfl
      simp [h0] at y0
      exact (live y0).elim
    refine ⟨y,h1.bound o,live,.inr ⟨k,x,o,d,same,u,h1⟩,n.from_negative c ny ?_⟩
    intro same1
    exact live ((same1.same_flux t.toFan c (h1.bound o) (e.bound t.within)).trans off)
  have z1 := t.toFan.root_lower c (fun i l s v => q ⟨i,l,s,v⟩)
  apply False.elim
  apply h
  refine ⟨z,e.bound t.within,.inr ⟨?_,?_⟩⟩
  · intro same
    exact v ((same.same_flux t.toFan c b (e.bound t.within)).trans off)
  rcases a with a|a <;> rcases e with e|e <;> rw [a,e] <;>
    first | exact z1 | exact z1.symm | exact (g (by omega)).elim

#print axioms OuterArm.repetition

end Morgan.Bank.Road
