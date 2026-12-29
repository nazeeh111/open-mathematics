import InteriorProbes
import FanCharge

/-! When two opposite ends cancel as vectors, the negative one passes through the positive one. Their charges, orientations and page are then forced. No uniqueness assumption on the boundary cut is needed. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


/-- The outer cuts agree on the window, and so do the two inner cuts. -/
structure TwoCuts (r : Road) (i j : Nat) : Prop extends r.Window i j where
  lt : i<j
  inner : r.EqualOn i j (i+1) j

theorem PrimitiveWindow.twoCuts (w : r.PrimitiveWindow i j) (c : r.Core) :
    r.TwoCuts i j := ⟨w.toWindow,w.lt,w.inset c⟩

theorem TwoCuts.increments (w : r.TwoCuts i j) (l : i ≤ k)
    (t : k ≤ j) (s : r.straight k) :
    r.wind (i+1) k - r.wind i k = -(r.wind (j+1) k - r.wind j k) := by
  rw [w.inner k l t s,w.equal k l t s,Int.neg_sub]

theorem Active.opposite_changes (a : r.Active) (m : i<r.len) (s : r.straight i)
    (u : r.dir i=true) (d : i ≠ j)
    (h : r.wind (i+1) i - r.wind i i = -(r.wind (j+1) i - r.wind j i)) :
    r.transit i j ∧ r.weight j = -r.weight i := by
  have v := a.weighted_change m s i
  have z := a.weighted_change m s j
  rw [h,Int.mul_neg,z] at v
  simp only [u,if_true,subtree,if_pos rfl,if_neg d,signal_off (no_self r i)] at v
  by_cases q : r.transit i j
  · rw [signal_on q] at v
    exact ⟨q,by omega⟩
  rw [signal_off q] at v
  exact False.elim (nonzero_weight r i (by omega))

/-- The arms have to align in reverse order. -/
theorem Good.reversed_arms (g : r.Good) (m : i<r.len) (n : j<r.len)
    (s : r.straight i) (d : r.transit i j) (e : r.weight j = -r.weight i) :
    r.contains i (j+1) ∧ r.contains (i+1) j := by
  rcases d.2 with ⟨x,y⟩|h
  · have v : r.chart.side i=r.chart.side j := by
      have a := g.onSame (Nat.le_of_lt m) (Nat.le_of_lt n) d.1
      change (if r.dir i = r.face i then (1:Int) else -1) =
        (if r.dir j = r.face j then (1:Int) else -1)
      unfold side at a
      revert a
      cases r.dir i <;> cases r.dir j <;> cases r.face i <;> cases r.face j <;> decide
    have f : r.weight j = r.weight i := by simp only [weight,v,g.align m n s x y]
    exact False.elim (nonzero_weight r i (by omega))
  exact h

theorem Good.mixed_marks (g : r.Good) (m : i<r.len) (n : j<r.len)
    (f : r.straight i) (q : r.straight j) (d : i%2=j%2)
    (p : r.dir i=true) (s : r.dir j=false)
    (a : r.contains i (j+1)) (b : r.contains (i+1) j) :
    r.read i (i+1)=r.read j (j+1) := by
  have t := g.onSame (Nat.le_of_lt m) (Nat.le_of_lt n) d
  have e := g.anti m n f a b
  unfold straight at f q
  simp only [read,glyph,← f,← q,p,s,side,e] at t ⊢
  revert t
  cases r.face i <;> cases r.face j <;>
    by_cases z : r.wall i false < r.wall (i+1) false <;> simp [z]

theorem TwoCuts.mixed (w : r.TwoCuts i j) (c : r.Core) (u : r.dir i ≠ r.dir j) :
    i%2=j%2 ∧ r.read i (i+1)=r.read j (j+1) ∧
    ((r.dir i=true ∧ r.contains i (j+1)) ∨ (r.dir j=true ∧ r.contains (j+1) i)) := by
  have l := w.lt
  have b := w.bound
  have m : i<r.len := by omega
  cases p : r.dir i
  · have q : r.dir j=true := by cases t : r.dir j <;> simp [t,p] at u ⊢
    have t := w.increments w.order (Nat.le_refl _) w.last
    obtain ⟨d,e⟩ := c.active.opposite_changes b w.last q (by omega : j≠i) (by omega)
    obtain ⟨a,v⟩ := c.good.reversed_arms b m w.last d e
    exact ⟨d.1.symm,(c.good.mixed_marks b m w.last w.first d.1 q p a v).symm,
      .inr ⟨q,v⟩⟩
  have q : r.dir j=false := by cases t : r.dir j <;> simp [t,p] at u ⊢
  obtain ⟨d,e⟩ := c.active.opposite_changes m w.first p (by omega : i≠j)
    (w.increments (Nat.le_refl _) w.order w.first)
  obtain ⟨a,v⟩ := c.good.reversed_arms m b w.first d e
  exact ⟨d.1,c.good.mixed_marks m b w.first w.last d.1 p q a v,.inl ⟨rfl,a⟩⟩

#print axioms TwoCuts.mixed
end Morgan.Bank.Road
