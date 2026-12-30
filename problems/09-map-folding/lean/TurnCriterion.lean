import MixedReturn

/-! An exact criterion on the original forest for replacing a coupled pair by one turn. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q : Nat}

theorem Coupled.both_clear (d : r.Coupled i j) (c : r.Core)
    (l : k<r.len) (p : k%2=i%2) (x : k≠i)
    (h : r.transit i k → r.transit j k) :
    r.clears i (j+1) k ∧ r.clears j (i+1) k := by
  by_cases t : r.transit i k
  · have g := c.good
    have f := h t
    have m := g.onSame (Nat.le_of_lt d.left) (Nat.le_of_lt d.right) d.goes.1
    have a := d.pair.1
    have b := d.pair.2.1.2
    have z := g.child d.left d.right d.pulse d.goes.2
    have s := (g.separated d.left).mp d.pulse
    obtain ⟨w,v⟩ := d.reverse g c.active
    exact ⟨g.clear_under (i:=i) (y:=j+1) (by have := d.left;omega) d.right
      (by rw [g.flip d.right,Bool.not_not,m]) a (z.symm.trans b) w s v f
      (.inr rfl) (.inl rfl) (by omega),
      (g.clear_under (i:=i+1) (y:=j) d.left (Nat.le_of_lt d.right)
      (by rw [g.flip d.left,m]) (d.pulse.symm.trans a) b v s.symm w f
      (.inl rfl) (.inr rfl) (by omega)).flip_join⟩
  exact d.clear c.good l p x t

/-- The other columns of the same subtree may be left in place
exactly when they belong to the chosen child's subtree. -/
theorem Coupled.clear_iff (d : r.Coupled i j) (c : r.Core)
    (l : k<r.len) (p : k%2=i%2) (x : k≠i) (y : k≠j) :
    (r.clears i (j+1) k ∨ r.clears j (i+1) k) ↔
      (r.transit i k → r.transit j k) := by
  have b : r.Branch i := ⟨d.left,d.pulse⟩
  obtain ⟨w,v⟩ := d.reverse c.good c.active
  constructor
  · intro t u
    rcases t with a|a
    · exact b.inside_turn c.good l d.right u d.goes y (.inl rfl) (.inr rfl) w a
    exact b.inside_turn c.good l d.right u d.goes y (.inr rfl) (.inl rfl) v a.flip_join
  intro h
  exact .inl (d.both_clear c l p x h).1

/-- An original coupled pair is a group return in either order. -/
theorem Coupled.mixed (d : r.Coupled p q) (c : r.Core)
    (a : (p=i ∧ q=j) ∨ (p=j ∧ q=i)) (l : i<j) :
    r.MixedReturn p i j := by
  have off (k) (m : i<k) (t : k<j) : ¬r.Member p k := by
    rintro (⟨e,_⟩|b)
    · omega
    have := d.pair.2.2 k (by have := d.left;have := d.right;omega) b
    omega
  obtain ⟨x,y,z⟩ := d.direction c.good c.active
  have t := c.good.child d.left d.right d.pulse d.goes.2
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨Nat.le_of_lt l,d.right,d.pulse,t,
      fun k _ f => (d.roof c).1 k (Nat.lt_of_le_of_lt f d.right)⟩,l,
      .inl ⟨rfl,x,d.pair.2.1⟩,z,off⟩
  exact ⟨⟨Nat.le_of_lt l,d.left,t,d.pulse,
    fun k _ f => (d.roof c).2.symm k (Nat.lt_of_le_of_lt f d.left)⟩,l,
    .inr ⟨rfl,x,d.pair.2.1⟩,by omega,off⟩

#print axioms Coupled.clear_iff
#print axioms Coupled.mixed
end Morgan.Bank.Road
