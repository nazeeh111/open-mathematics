import FacingDrop
import TwoRuns

/-! A coordinate separating every interior column from the exterior forces the steps at its ends to be comparable. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q : Nat}

/-- A coordinate constant on the open path can change only at
its two ends. If it changes, it must be a single-child step. -/
theorem Branch.changes_inside (d : r.Branch p) (c : r.Core)
    (w : ∀ i j, ¬r.Only i j)
    (h : ∀ k, 0<k → k+1<r.len → r.Branch k → r.increment k p=0) :
    r.increment 0 p=0 := by
  have m := d.within
  have l := c.bound
  have endOnly (k) (v : k<r.len) (a : r.transit p k) : k=0 ∨ k=r.len-1 := by
    by_cases z : 0<k ∧ k+1<r.len
    · exact (c.active.passes d a (h k z.1 z.2
        ⟨v,c.good.child m v d.pulse a.2⟩)).elim
    omega
  have none (e : p=0 ∨ p=r.len-1) (k) (v : k<r.len) : ¬r.transit p k := by
    intro t
    have a := endOnly k v t
    have b := t.diff
    apply w p k ⟨m,v,d.pulse,t,?_⟩
    intro j u q
    have := endOnly j u q
    have := q.diff
    omega
  have s : r.Branch 0 := ⟨c.ends.1,c.first⟩
  by_cases e : p=0 ∨ p=r.len-1
  · rw [free_increment c.active s (none e _ c.ends.1)]
    have f := (c.active.no_descendants m d.pulse (none e)).1
    rw [if_neg (by rintro ⟨rfl,t⟩;simp [f] at t)]
  have f : r.dir p=false := by
    cases u : r.dir p
    · rfl
    have v := h p (by omega) (by omega) d
    simp [free_increment c.active d (no_self r p),u] at v
  by_cases t : r.transit p 0
  · have t' : r.transit p (r.len-1) := by
      apply Classical.byContradiction
      intro y
      apply w p 0 ⟨m,c.ends.1,d.pulse,t,?_⟩
      intro k u v
      exact (endOnly k u v).resolve_right (fun a => y (a ▸ v))
    have tip (k) (v : k<r.len) (a : r.transit p k) : r.Tip k := by
      have y := endOnly k v a
      have b := c.good.child m v d.pulse a.2
      refine ⟨v,b,?_⟩
      intro j u z
      apply w k j ⟨v,u,b,z,?_⟩
      intro n l t
      have := endOnly j u (a.trans z)
      have := endOnly n l (a.trans t)
      have := z.diff
      have := t.diff
      omega
    have d0 : r.Direct p 0 := ⟨t,fun k v a => (tip k v a).none _ c.ends.1⟩
    have g := (c.inner_child (tip 0 c.ends.1 t) (tip _ (by omega) t') (by omega : 0<p)
      (by omega) d.pulse f c.ends.1 d0).2.1
    omega
  rw [free_increment c.active s t,if_neg (by omega)]

/-- A run coordinate equal to one at every interior column. -/
def CommonRun (r : Road) (i j : Nat) :=
  ∀ k, 0<k → k<r.len → r.runValue i j k=1

theorem CommonRun.same (u : r.CommonRun i j) (l : 0<k) (v : k+1<r.len) :
    r.increment k i = r.increment k j := by
  have b := u k l (by omega)
  have t := u (k+1) (by omega) v
  unfold runValue at b t
  unfold increment
  omega

theorem Branch.above_change (c : r.Core) (b : r.Branch k) (u : r.increment k i≠0) :
    r.touch i k := by
  by_cases t : r.transit i k
  · exact .inr t
  left
  rw [free_increment c.active b t] at u
  split at u
  · next v => exact v.1
  exact False.elim (u rfl)

theorem CommonRun.nested (u : r.CommonRun i j) (s : r.successive i j) (c : r.Core)
    (w : ∀ i j, ¬r.Only i j) : r.transit i j ∨ r.transit j i := by
  have m := s.1
  have d := s.2.1
  have x : r.Branch i := ⟨by omega,s.2.2.1⟩
  have y : r.Branch j := ⟨d,s.2.2.2.1⟩
  apply Classical.byContradiction
  intro no
  have t (k) (l : 0<k) (v : k+1<r.len) (b : r.Branch k) : r.increment k i=0 := by
    apply Classical.byContradiction
    intro h
    have a := Branch.above_change c b h
    rw [u.same l v] at h
    have f := Branch.above_change c b h
    apply no
    rcases a with rfl|a
    · exact .inr (f.resolve_left (by omega))
    rcases f with rfl|f
    · exact .inl a
    exact c.good.forest x.within d b.within x.pulse y.pulse a f (by omega)
  have p := x.changes_inside c w t
  have q := y.changes_inside c w (fun k a b g => (u.same a b).symm.trans (t k a b g))
  have h := u 1 (by omega) c.bound
  rw [increment,wind_zero,Int.sub_zero] at p q
  change r.wind 1 i=0 at p
  change r.wind 1 j=0 at q
  rw [runValue,p,q] at h
  exact absurd h (by decide)

#print axioms CommonRun.nested

end Morgan.Bank.Road
