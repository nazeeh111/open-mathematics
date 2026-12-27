import SideLocus
import CancelSection
import ResidualCore

/-! Every lowest nonleaf in a shortest failure forces a change of side
along a single parent-child link. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p m : Nat}

theorem FarArm.edge (t : r.FarArm p m) (c : r.Core) (l : i<r.len)
    (q : r.jump p i) : ¬r.Beyond p i := by
  intro w
  have x := (t.activeSide _ _ l q (.inl rfl)).mp w.1
  have y := (t.activeSide _ _ l q (.inr rfl)).mp w.2
  have := x.unique y t.toTwig c.good t.arm l (.inl rfl) (.inr rfl)
  omega


/-- To obstruct a visit, the side change must be below a positive
step strictly inside that visit. -/
def Route (r : Road) (p i j : Nat) :=
  ∃ k a b, i<k ∧ k<j ∧ r.straight k ∧ r.dir k=true ∧
    r.touch k a ∧ r.Escape p a b

theorem InsidePass.trapped (v : r.InsidePass p m i j) (t : r.FarArm p m)
    (c : r.Core) (h : ¬r.Route p i j) (l : i<k) (u : k<j)
    (s : r.straight k) : ∀ a b, r.touch k a → ¬r.Escape p a b := by
  intro a b w e
  cases f : r.dir k
  · have x := t.leaves i (Nat.lt_trans v.lt v.last) v.into
    have y := t.leaves j v.last v.out
    rcases w with rfl|w
    · obtain ⟨_,v1,v2⟩ := c.inner_child x y l u s f e.lower e.child
      exact e.ends ⟨v.beyond t c v1 (by omega),v.beyond t c (by omega) v2⟩
    obtain ⟨z,l1,d,q⟩ := c.good.first_branch e.upper w
    obtain ⟨v0,v1,v2⟩ := c.inner_child x y l u s f l1 d
    exact h ⟨z,a,b,v1,v2,c.good.child (by have := v.last;omega) l1 s d.1.2,v0,q,e⟩
  exact h ⟨k,a,b,l,u,s,f,w,e⟩

/-- Vanishing at the first visit propagates to all paired visits on
the chosen arm. This works even when a descendant is in another visit. -/
theorem InsidePass.cancelled (v : r.InsidePass p m i j) (t : r.FarArm p m)
    (c : r.Core) (h : ¬r.Route p i j) :
    r.Cancelled i j := by
  have l := Nat.lt_trans v.lt v.last
  have u := v.last
  intro k a b s
  rw [balanced_iff,balanced_iff]
  by_cases e : k=i
  · subst k
    exact ⟨(t.leaves _ l v.into).zero _ (by omega),(t.leaves _ l v.into).zero _ (by omega)⟩
  by_cases e1 : k=j
  · subst k
    exact ⟨(t.leaves _ u v.out).zero _ (by omega),(t.leaves _ u v.out).zero _ (by omega)⟩
  have o : k<r.len := by omega
  have d : r.Beyond p k :=
    ⟨v.beyond t c (by omega) (by omega),v.beyond t c (by omega) (by omega)⟩
  have g := v.trapped t c h (by omega : i<k) (by omega : k<j) s
  have li : ¬r.transit k i :=
    fun h => t.edge c l (.inr v.into) (c.good.beyond_path o s d l h g)
  have lj : ¬r.transit k j :=
    fun h => t.edge c u (.inr v.out) (c.good.beyond_path o s d u h g)
  have q := t.toTwig.beyond_zero c t g o s d l (.inr v.into) (.inr rfl) v.left
  have w := t.toTwig.beyond_zero c t g o s d u (.inr v.out) (.inl rfl) v.right
  constructor
  · rw [wind,crossing,if_neg (by omega : ¬k<i)]
    rwa [wind,crossing,if_neg (by omega : ¬k<i+1),total_step,signal_off li,Int.add_zero] at q
  rw [wind,crossing,if_pos (by omega : k<j)] at w
  rw [wind,crossing,if_pos (by omega : k<j+1),total_step,signal_off lj,Int.add_zero]
  exact w

theorem Core.not_both_tips (c : r.Core) (s : r.Tip 0) (t : r.Tip (r.len-1)) : False := by
  obtain ⟨p,l,f,h,d,_⟩ := c.negative_ends (s.ground c.active).1 (t.ground c.active).1
  have z : p≠0 := d.1.1.diff
  have y : p≠r.len-1 := by
    intro v
    rw [v] at d
    exact t.none _ c.ends.1 d.1.1
  exact Bool.noConfusion ((c.inner_child s t (by omega) (by omega) f h c.ends.1 d.1).1.symm.trans
    (s.ground c.active).1)

theorem InsidePass.reduce (v : r.InsidePass p m i j) (f : r.FarArm p m)
    (c : r.Core) (q : r.freePair i j) (g : ¬r.Route p i j)
    (ih : ActiveBefore r.len) : r.Paper := by
  have t := f.toTwig
  have u := v.last
  have l := Nat.lt_trans v.lt u
  have lt := v.lt
  have x := t.leaves i l v.into
  have z := t.leaves j u v.out
  have d := t.port c l v.into
  have e := t.port c u v.out
  have l1 : 0<i := by
    by_cases a1 : i=0
    · have := c.edge_sibling t.within t.pulse l u d e (.inl rfl) (.inl a1)
      exact (c.not_both_tips (a1 ▸ x) ((by omega : j=r.len-1) ▸ z)).elim
    omega
  have u1 : j+1<r.len := by
    by_cases a1 : j+1=r.len
    · have := c.edge_sibling t.within t.pulse u l e d (.inr rfl) (.inr a1)
      omega
    omega
  exact (v.cancelled f c g).shorten (x.clips z c t.within t.pulse v.into v.out lt q)
    c l1 u1 x z ih

theorem Residual.route (d : r.Residual) (t : r.Twig p) :
    ∃ m i j, r.FarArm p m ∧ r.InsidePass p m i j ∧ r.freePair i j ∧ r.Route p i j := by
  have c := d.toCore
  obtain ⟨m,f⟩ := t.far c
  have y := f.covered c
  obtain ⟨a,b,h⟩ := y.pair t c.good f.arm d.noOnly
  obtain ⟨i,j,v,q⟩ := h.ear t c.good f.arm y
  exact ⟨m,i,j,f,v,q,Classical.byContradiction fun g =>
    d.missing (v.reduce f c q g d.shorter)⟩

theorem Residual.escape (d : r.Residual) (t : r.Twig p) :
    ∃ i j, r.Escape p i j := by
  obtain ⟨_,_,_,_,_,_,_,i,j,_,_,_,_,_,e⟩ := d.route t
  exact ⟨i,j,e⟩

#print axioms Residual.route
#print axioms Residual.escape
end Morgan.Bank.Road
