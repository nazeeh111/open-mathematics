import CutClosure

/-! All contacts of a group either have both cuts supported on A or all fail this test. Enlarging a closed set this way never adds a positive step. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {A : Nat → Prop} {p q x y : Nat}

theorem Needed.nonleaf (b : r.Needed i) : ¬r.Tip i := by
  obtain ⟨x,u,v⟩ := b.used
  exact fun t => v (t.zero x u)

/-- Retain a step if its cuts require only coordinates from A. -/
def Retain (r : Road) (A : Nat → Prop) (i : Nat) :=
  r.Branch i ∧ r.SupportedAt A i ∧ r.SupportedAt A (i+1)

theorem CutClosed.retain (h : r.CutClosed A) : r.CutClosed (r.Retain A) := by
  rintro i ⟨s,x,y⟩
  exact ⟨s,x.weaken h,y.weaken h⟩

theorem Retain.positive (v : r.Retain A i) (c : r.Core) (p : r.dir i=true) : A i := by
  apply Classical.byContradiction
  intro off
  have b := v.1
  have u := c.active.enter b.within b.pulse
  have w := c.active.leave b.within b.pulse
  simp [base,p,v.2.1 _ b off,v.2.2 _ b off] at u w
  omega

theorem Retain.cut (v : r.Retain A i) (h : limb i x) : r.SupportedAt A x := by
  rcases h with rfl|rfl
  · exact v.2.1
  exact v.2.2

theorem Retain.cross (u : r.Retain A i) (c : r.Core) (s : r.Branch p)
    (f : r.Member p i) (g : r.Member p j) (b : j<r.len) : r.Retain A j := by
  have v {y : Nat} (h : limb j y) : r.SupportedAt A y := by
    obtain ⟨x,t,z⟩ := g.arms f c s b u.1.within h
    exact (u.cut t).move z.symm
  exact ⟨⟨b,g.straight c s b⟩,v (.inl rfl),v (.inr rfl)⟩

theorem Core.member_fixed (c : r.Core) (s : r.Branch p) (l : i<r.len)
    (h : ¬r.Member p i) : r.groupCut p i = r.groupCut p (i+1) := by
  have a := c.group_change s l
  rw [if_neg h] at a
  omega

/-- An edge cannot be crossed by two different groups. A change of
the second group's coordinate at i is detected at every contact j. -/
theorem Member.propagate (u : r.Member p i) (v : r.Member p j) (w : r.Member q i)
    (c : r.Core) (b : r.Branch p) (d : r.Branch q)
    (l : i<r.len) (m : j<r.len) : r.Member q j := by
  apply Classical.byContradiction
  intro no
  have g := c.member_fixed d m no
  have h {x : Nat} (a : limb i x) : r.groupCut q x = r.groupCut q j := by
    obtain ⟨y,t,z⟩ := u.arms v c b l m a
    rcases t with rfl|rfl
    · exact z.group c d
    exact (z.group c d).trans g.symm
  exact w.move c d l ((h (.inr rfl)).trans (h (.inl rfl)).symm)

#print axioms Retain.cross
#print axioms Member.propagate

end Morgan.Bank.Road
