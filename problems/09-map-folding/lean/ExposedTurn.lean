import TurnCriterion

/-! Testing a turn at an available value. Only the branches outside the chosen child's subtree obstruct it. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x : Nat}

/-- A value of the full upper walk which is also seen on a
lower-zero cut, with the indicated block all on one side. -/
def AtStart (r : Road) (i j : Nat) :=
  ∃ x, r.FlatLower (r.pulseList 0 r.len) x ∧ r.EqualWind i x ∧ (x≤i ∨ j<x)

theorem AtStart.constant (v : r.AtStart i j) (w : r.Window i j) :
    r.ConstantAt i j i := by
  obtain ⟨x,d,a,h⟩ := v
  have b := w.bound
  have m := w.order
  intro k l u s
  have e := d k (by simp [pulseList,List.mem_range',s,show k<r.len by omega])
    i (by simp [pulseList,List.mem_range',w.first,show i<r.len by omega])
  rw [a k (by omega) s,a i (by omega) w.first]
  unfold lowerAt at e
  split at e <;> split at e <;> omega

theorem Coupled.clip_left (d : r.Coupled p q) (c : r.Core) (lt : p<q)
    (h : ∀ k, k<r.len → k<p ∨ q<k → r.transit p k → r.transit q k) :
    r.Clip p (q+1) := by
  have b := d.right
  have e := d.goes.1
  have v := c.good.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt b) e
  refine ⟨by omega,b,by omega,by rw [c.good.flip b,v],(d.hooks c.good c.active).1.to_out,?_⟩
  intro k m a o
  exact (d.both_clear c m a (by omega) (h k m o)).1

theorem Coupled.clip_right (d : r.Coupled p q) (c : r.Core) (lt : q<p)
    (h : ∀ k, k<r.len → k<q ∨ p<k → r.transit p k → r.transit q k) :
    r.Clip q (p+1) := by
  have b := d.left
  have e := d.goes.1
  have v := c.good.onSame (Nat.le_of_lt b) (Nat.le_of_lt d.right) e
  refine ⟨by omega,b,by omega,by rw [c.good.flip b,v],(d.hooks c.good c.active).2.to_out,?_⟩
  intro k m a o
  exact (d.both_clear c m (a.trans e.symm) (by omega) (h k m o)).2

/-- The exposed mixed pair need not exhaust the subtree.
A branch below its negative member may extend arbitrarily
far in either direction. -/
theorem Coupled.use_turn (d : r.Coupled p q) (c : r.Core)
    (v : r.AtStart (min p q) (max p q))
    (l : 0<min p q ∨ max p q+1<r.len)
    (h : ∀ k, k<r.len → k<min p q ∨ max p q<k → r.transit p k → r.transit q k)
    (s : ActiveBefore r.len) : r.Paper := by
  rcases Nat.lt_or_gt_of_ne d.goes.diff with t|t
  · rw [Nat.min_eq_left (Nat.le_of_lt t),Nat.max_eq_right (Nat.le_of_lt t)] at v l h
    have z := d.mixed c (.inl ⟨rfl,rfl⟩) t
    exact z.solve c (d.clip_left c t h) (v.constant z.toWindow) l s
  rw [Nat.min_eq_right (Nat.le_of_lt t),Nat.max_eq_left (Nat.le_of_lt t)] at v l h
  have z := d.mixed c (.inr ⟨rfl,rfl⟩) t
  exact z.solve c (d.clip_right c t h) (v.constant z.toWindow) l s

theorem Residual.turn_obstacle (d : r.Residual) (t : r.Coupled p q)
    (v : r.AtStart (min p q) (max p q))
    (l : 0<min p q ∨ max p q+1<r.len) :
    ∃ k, k<r.len ∧ (k<min p q ∨ max p q<k) ∧ r.transit p k ∧ ¬r.transit q k := by
  apply Classical.byContradiction
  intro no
  apply d.missing
  apply t.use_turn d.toCore v l _ d.shorter
  intro k m h a
  exact Classical.byContradiction (fun b => no ⟨k,m,h,a,b⟩)

#print axioms Coupled.use_turn
#print axioms Residual.turn_obstacle
end Morgan.Bank.Road
