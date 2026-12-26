import NestedClip

/-! At a transverse cut between the arms of a disjoint step, the
only same-page hinges separating its wall ranks are transits. -/
namespace Morgan.Bank.Road
open Arches

variable {r : Road} {i j k : Nat} {a b : Bool}

theorem within (r : Road) (i x : Nat) :
    inside (r.wall i false) (r.wall i true) x ↔ r.lo i < x ∧ x < r.hi i := by
  unfold inside lo hi
  omega

theorem through_wall (g : r.Good) (l : i ≤ r.len) (u : j ≤ r.len) (d : i≠j) :
    inside (r.wall i false) (r.wall i true) (r.wall j a) ↔ r.contains i j := by
  have s := g.seam l u d
  change inside _ _ _ ↔ inside _ _ _ at s
  rw [within,within] at s
  rw [within]
  unfold contains
  unfold lo hi at s ⊢
  cases a <;> omega

theorem Good.hinge_split (g : r.Good) (l : i ≤ r.len) (u : k < r.len)
    (d : i≠k) (p : i≠k+1)
    (t : ¬Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall i true)) :
    (r.contains i k ∧ ¬r.contains i (k+1)) ∨ (¬r.contains i k ∧ r.contains i (k+1)) := by
  have x : ¬Apart (r.wall i false) (r.wall i true) (r.wall k a) (r.wall (k+1) a) := by
    intro h
    apply t
    apply swap h <;> apply g.ne <;> first | omega | exact .inl (by omega)
  unfold Apart at x
  rw [through_wall g (by omega) (by omega) (by omega),
    through_wall g (by omega) (by omega) (by omega)] at x
  by_cases h : r.contains i k
  · exact .inl ⟨h,fun n => x ⟨fun _ => n,fun _ => h⟩⟩
  exact .inr ⟨h,Classical.byContradiction (fun n => x ⟨fun z => (h z).elim,fun z => (n z).elim⟩)⟩

theorem Good.band (g : r.Good) (l : i < r.len) (u : k < r.len) (f : r.straight i)
    (d : i≠k) (p : i%2=k%2) (t : ¬r.transit i k) :
    Apart (r.wall k a) (r.wall (k+1) a) (r.wall i false) (r.wall i true) := by
  apply Classical.byContradiction
  intro h
  have y : ¬Apart (r.wall k a) (r.wall (k+1) a) (r.wall (i+1) false)
      (r.wall (i+1) true) := by
    intro b
    exact h ((g.along u l p.symm (.inl d.symm)).trans
      (b.trans (g.along u l p.symm (.inl d.symm)).symm))
  have s := (g.separated l).mp f
  rcases g.hinge_split (Nat.le_of_lt l) u d (by omega) h with ⟨x,_⟩|⟨_,x⟩ <;>
    rcases g.hinge_split (i:=i+1) l u (by omega) (by omega) y with ⟨z,_⟩|⟨_,z⟩
  · exact no_both s (g.order (by omega)) x z
  · exact t ⟨p,.inl ⟨x,z⟩⟩
  · exact t ⟨p,.inr ⟨x,z⟩⟩
  exact no_both s (g.order (by omega)) x z

end Morgan.Bank.Road
