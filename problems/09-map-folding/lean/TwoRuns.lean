import RunCoordinates

/-! Two steps that change different coordinates cannot be interleaved
arbitrarily. This is the two-coordinate form of the tree argument.
It avoids choosing a global representation of the tree. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {l m x y : Nat}

/-- If changing the first count requires a nonzero second count,
then a nonzero first count forces that exact second count. -/
theorem pinned_counts {f g : Nat → Int} {u v : Int}
    (fz : f 0=0) (gz : g 0=0) (p : u≠0)
    (a : ∀ n, f n≠f (n+1) → g n=u ∧ g (n+1)=u)
    (b : ∀ n, g n≠g (n+1) → f n=v ∧ f (n+1)=v)
    (t : f z≠0) : g z=u := by
  suffices ∀ n, f n=0 ∧ g n=0 ∨ v=0 ∧ (f n≠0 → g n=u) by
    rcases this z with ⟨w,_⟩|⟨_,w⟩
    · exact (t w).elim
    exact w t
  intro n
  induction n with
  | zero => exact .inl ⟨fz,gz⟩
  | succ n ih =>
    rcases ih with ⟨h,d⟩|⟨e,w⟩
    · have m : f n=f (n+1) := Classical.byContradiction (fun q => p ((a n q).1.symm.trans d))
      by_cases y : g n=g (n+1)
      · exact .inl ⟨m.symm.trans h,y.symm.trans d⟩
      exact .inr ⟨(b n y).1.symm.trans h,fun o => (o (m.symm.trans h)).elim⟩
    right
    refine ⟨e,?_⟩
    intro q
    by_cases d : f n=f (n+1)
    · have h := w (d.symm ▸ q)
      exact (show g n=g (n+1) from Classical.byContradiction
        (fun o => q ((b n o).2.trans e))).symm.trans h
    exact (a n d).2

theorem Core.fixed_other (c : r.Core) (u : r.successive i j)
    (v : r.successive l m) (o : j≤l ∨ m≤i)
    (z : Nat) (h : r.runCount i j z≠r.runCount i j (z+1)) :
    r.runCount l m z=r.runValue l m (i+1) ∧
    r.runCount l m (z+1)=r.runValue l m (i+1) := by
  obtain ⟨k,b,d,a,rfl⟩ := runCount_change r u.1 h
  have q := u.2.1
  have q1 := v.2.1
  have q2 := v.1
  have e : r.runValue l m k=r.runValue l m (i+1) := by
    have t := (u.within b d).move_wind c.good (by omega) (by omega)
    rw [runValue,runValue,t _ (by omega : l<r.len) v.2.2.1,t _ q1 v.2.2.2.1]
  rw [← e]
  exact ⟨c.upper_count v (by omega) (by omega) (Beside.at_wall r k a) (.inr (by omega)),
    c.upper_count v (by omega) (by omega) (c.good.after_wall (by omega) a) (.inr (by omega))⟩

theorem Core.two_runs (c : r.Core) (u : r.successive i j)
    (v : r.successive l m) (o : j≤l ∨ m≤i) (b : 0<k) (d : k<r.len)
    (t : r.runValue i j k≠0) (q : r.runValue l m k=0) :
    r.runValue l m (i+1)=0 := by
  obtain ⟨z,a,p,h⟩ := c.good.upper_gap d
  have w := c.upper_count u b d p (.inl h)
  have e := c.upper_count v b d p (.inl h)
  apply Classical.byContradiction
  intro no
  have m1 := pinned_counts (z:=z) (runCount_zero r i j) (runCount_zero r l m) no
    (c.fixed_other u v o) (c.fixed_other v u o.symm) (fun s => t (w.symm.trans s))
  exact no (m1.symm.trans (e.trans q))

#print axioms Core.two_runs
end Morgan.Bank.Road
