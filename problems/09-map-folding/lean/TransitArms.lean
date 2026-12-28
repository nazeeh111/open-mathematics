import WindTurns

/-! The two columns incident to a straight step form its two arms.
An intervening same-page step can separate them only by passing
through both. -/
namespace Morgan.Bank.Road
open Arches

def limb (i x : Nat) := x=i ∨ x=i+1

def Direct (r : Road) (i j : Nat) :=
  r.transit i j ∧ ∀ k, k<r.len → r.transit i k → ¬r.transit k j

variable {r : Road} {i j k a b x y : Nat}

theorem limb.bound (e : limb i a) (l : i<r.len) : a≤r.len := by
  unfold limb at e
  omega

theorem limb.disjoint (u : limb i a) (v : limb j b) (p : i%2=j%2)
    (d : i≠j) : a≠b := by
  unfold limb at *
  omega

theorem transit.diff (d : r.transit i j) : i≠j := fun h => no_self r j (h ▸ d)

theorem transit.covered (d : r.transit i j) (h : limb j b) :
    ∃ a, limb i a ∧ r.contains a b := by
  rcases h with rfl|rfl <;> rcases d.2 with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨_,.inl rfl,s⟩
  · exact ⟨_,.inr rfl,t⟩
  · exact ⟨_,.inr rfl,t⟩
  exact ⟨_,.inl rfl,s⟩

theorem Good.uniform (g : r.Good) (l : i<r.len) (m : j<r.len)
    (s : r.straight i) (p : i%2=j%2) (v : r.clearOf j i) (w : limb i a) :
    r.contains a j ↔ r.contains a (j+1) := by
  have t := g.openBand (a:=false) l m s p v
  have q : Apart (r.wall j false) (r.wall (j+1) false)
      (r.wall a false) (r.wall a true) := by
    rcases w with rfl|rfl
    · exact t.first _
    exact (t false false).symm.trans (t false true)
  have d (k : Nat) (b : limb j k) := w.disjoint b p (Ne.symm v.1)
  have u := w.bound l
  rw [← through_wall (a:=false) g u (by omega) (d j (.inl rfl)),
    ← through_wall (a:=false) g u m (d _ (.inr rfl))]
  apply swap q <;> apply g.ne <;> first | omega | exact .inl (Ne.symm (d _ (.inl rfl))) |
    exact .inl (Ne.symm (d _ (.inr rfl)))

theorem Good.two_limbs (g : r.Good) (l : i<r.len) (m : j<r.len)
    (s : r.straight i) (d : r.transit i j) (u : limb i a)
    : ¬ (r.contains a j ∧ r.contains a (j+1)) := by
  have z := (g.separated l).mp s
  have t := g.order (i:=j) (by omega)
  have f := g.order (i:=j+1) m
  have h := d.2
  unfold Below at z
  unfold spans contains at h
  rcases u with rfl|rfl <;> unfold contains <;> omega

theorem Good.thread (g : r.Good) (l : i<r.len) (m : j<r.len) (o : k<r.len)
    (s : r.straight i) (d : r.transit i j) (u : limb i a)
    (h : limb k x) (v : limb j b) (f : r.contains a x) (z : r.contains x b)
    (p : i%2=k%2) (q : r.straight k) : r.transit k j := by
  have y := g.two_limbs l m s d u
  have e : k≠j := by
    rintro rfl
    have c := (g.separated o).mp q
    have t := g.order (i:=k) (by omega)
    have w := g.order (i:=k+1) o
    unfold Below at c
    rcases h with rfl|rfl <;> rcases v with rfl|rfl <;> unfold contains at z <;> omega
  apply Classical.byContradiction
  intro rj
  have w := g.uniform o m q (p.symm.trans d.1) ⟨Ne.symm e,rj⟩ h
  rcases v with rfl|rfl
  · exact y ⟨f.trans z,f.trans (w.mp z)⟩
  exact y ⟨f.trans (w.mpr z),f.trans z⟩

end Morgan.Bank.Road
