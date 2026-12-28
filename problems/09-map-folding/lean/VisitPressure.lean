import ThirdMark

/-! Every obstructed visit below a nonleaf end needs two positive
steps. The extra step need not be on the page of the end. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {e p q h m x y : Nat}

theorem Core.lift_nonleaf (c : r.Core) (s : r.Tip i) (t : r.Tip j)
    (l : i<h) (u : h<j) (w : r.straight h) (n : ¬r.Tip h)
    (v : r.HitPair e p i j q k) (r1 : h≠q) (r2 : h≠k) :
    ∃ x, i<x ∧ x<j ∧ r.straight x ∧ r.dir x=true ∧ x≠k := by
  cases f : r.dir h
  · have y := t.within
    have l1 := Nat.lt_trans u y
    have v1 : ∃ x, x<r.len ∧ r.transit h x := by
      apply Classical.byContradiction
      intro a
      exact n ⟨l1,w,fun _ b d => a ⟨_,b,d⟩⟩
    obtain ⟨x,b,d⟩ := v1
    obtain ⟨a,a1,a2,_⟩ := c.good.first_branch b d
    obtain ⟨z,g1,g2⟩ := c.inner_child s t l u w f a1 a2
    refine ⟨a,g1,g2,c.good.child l1 a1 w a2.1.2,z,?_⟩
    intro eq
    subst a
    have q1 := Nat.lt_trans v.qright y
    rcases c.good.forest l1 q1 a1 w v.qmark a2.1 v.link.1 r1 with d1|d1
    · exact a2.2 _ q1 d1 v.link.1
    exact v.link.2 _ l1 d1 a2.1
  exact ⟨h,l,u,w,f,r2⟩

structure NeedsTwo (r : Road) (e p m i j : Nat) : Prop where
  arm : limb p m
  visit : r.InsidePass p m i j
  free : r.freePair i j
  two : ∃ q k h, r.HitPair e p i j q k ∧
    i<h ∧ h<j ∧ r.straight h ∧ r.dir h=true ∧ h≠k

theorem InsidePass.needs_two (v : r.InsidePass p m i j) (d : r.Residual)
    (u : r.OuterBranch e) (edge : e=0 ∨ e=r.len-1) (t : r.Twig p)
    (path : r.touch e p) (a : limb p m) (b : r.freePair i j) : r.NeedsTwo e p m i j := by
  obtain ⟨q,k,z⟩ := v.on_branch d t a b u path
  obtain ⟨h,l,w,f,n,v1,v2⟩ := v.third_branch d u edge t a b z
  obtain ⟨x,g⟩ := d.toCore.lift_nonleaf
    (t.leaves _ (Nat.lt_trans v.lt v.last) v.into) (t.leaves _ v.last v.out)
    l w f n z v1 v2
  exact ⟨a,v,b,q,k,x,z,g⟩

theorem Residual.paired_pressure (d : r.Residual)
    (u : r.OuterBranch e) (edge : e=0 ∨ e=r.len-1) (t : r.Twig p)
    (path : r.touch e p) (s : r.dir p=true) (w : r.Outlying p) :
    ∃ i j x y, r.NeedsTwo e p p i j ∧ r.NeedsTwo e p (p+1) x y ∧ (j≤x ∨ y≤i) := by
  obtain ⟨i,j,f,b⟩ := t.both_visits d.toCore s w d.noOnly (show limb p p from .inl rfl)
  obtain ⟨x,y,g,b1⟩ := t.both_visits d.toCore s w d.noOnly (show limb p (p+1) from .inr rfl)
  refine ⟨i,j,x,y,f.needs_two d u edge t path (.inl rfl) b,
    g.needs_two d u edge t path (.inr rfl) b1,?_⟩
  have ix : i≠x := by
    intro eq
    subst x
    have l := Nat.lt_trans f.lt f.last
    have := limb.unique_container (.inl rfl) (.inr rfl) d.toCore t.within t.pulse
      l (f.left.under f.into) (g.left.under g.into)
    omega
  rcases Nat.lt_or_gt_of_ne ix with l|l
  · exact .inl (Nat.le_of_not_gt fun h1 => f.gap x l h1 g.firstHit)
  exact .inr (Nat.le_of_not_gt fun h1 => g.gap i l h1 f.firstHit)

#print axioms Residual.paired_pressure

end Morgan.Bank.Road
