import VisitChoice

/-! A positive step with only leaf children is removable if its family
is last to appear. Here "last" refers to the first occurrence of
each positive step or one of its immediate children. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p x : Nat}

theorem Fan.leaf_sum (f : r.Fan p) (c : r.Core) (l : x≤r.len)
    (h : ∀ i, i<r.len → r.Direct p i → r.Tip i) :
    r.flux p x = r.weight p * r.wind x p := by
  rw [← f.project c l,total_one f.within]
  · rw [spoke_on (.inl rfl)]
  intro i u e
  by_cases v : r.inFan p i
  · have d := v.resolve_left (Ne.symm e)
    rw [(h _ u d).zero x l,Int.mul_zero]
  rw [spoke_off v,Int.zero_mul]

theorem Fan.lowest (f : r.Fan p) (c : r.Core)
    (h : ∀ i, i<r.len → r.Direct p i → r.Tip i) : r.Twig p := by
  obtain ⟨i,m,w⟩ := c.good.has_port f.within f.pulse c.active f.positive
  refine ⟨f.within,f.pulse,⟨i,m,w.1.1⟩,?_⟩
  intro j l d
  obtain ⟨k,u,b,z⟩ := c.good.first_branch l d
  have y := h _ u b
  rcases z with rfl|z
  · exact y
  exact (y.none _ l z).elim

theorem Latest.leaves (f : r.Latest p k) (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (h : ∀ i, i<r.len → r.Direct p i → r.Tip i)
    (ih : ActiveBefore r.len) : r.Paper := by
  apply (f.toFan.lowest c h).peel c w _ ih
  intro i l s d v z
  apply f.from_one c l s d
  · rw [f.toFan.leaf_sum c (Nat.le_of_lt l) h]
    exact fun y => (Int.mul_eq_zero.mp y).elim (nonzero_weight _ _) v
  rw [f.toFan.leaf_sum c l h]
  exact fun y => (Int.mul_eq_zero.mp y).elim (nonzero_weight _ _) z

theorem Latest.blocker (f : r.Latest p k) (c : r.Core) (w : ∀ i j, ¬r.Only i j)
    (ih : ActiveBefore r.len) (b : ¬r.Paper) :
    ∃ i j, i<r.len ∧ j<r.len ∧ r.Port p i ∧ r.Direct i j ∧
      ∃ v, v<r.len ∧ r.Port p v ∧ v≠i := by
  apply Classical.byContradiction
  intro q
  apply b
  apply f.leaves c w _ ih
  intro i l d
  refine ⟨l,c.good.child f.within l f.pulse d.1.2,?_⟩
  intro y u e
  obtain ⟨j,m,z,_⟩ := c.good.first_branch u e
  have h : r.Port p i := ⟨d,f.branches _ l d⟩
  by_cases g : ∀ v, v<r.len → r.Direct p v → v=i
  · have a : r.Single p i :=
      ⟨⟨f.within,l,f.pulse,f.positive,h,fun _ l1 d1 => g _ l1 d1.1⟩,g⟩
    exact b (a.used c ih)
  apply g
  intro v l1 d1
  exact Classical.byContradiction fun k1 =>
    q ⟨i,j,l,m,h,z,v,l1,⟨d1,f.branches _ l1 d1⟩,k1⟩

#print axioms Latest.blocker


end Morgan.Bank.Road
