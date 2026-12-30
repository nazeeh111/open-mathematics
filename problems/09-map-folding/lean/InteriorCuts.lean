import RootRun
import NoCommon

/-! Every interior column determines a unique first run. A core with no one-descendant shortcut admits two distinct interior starts. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q : Nat}

/-- Test availability by comparing consecutive coordinates
of the lower vector. -/
theorem RootRun.flat (h : r.RootRun i j) (c : r.Core) :
    r.FlatLower (r.pulseList 0 r.len) j := by
  have s := h.next
  have m := s.1
  have d := s.2.1
  have t := s.2.2.2.2.move_wind c.good (by omega) (by omega)
  have chain (l v) (a : r.successive l v) : r.lowerAt j l=r.lowerAt j v := by
    have x := a.1
    have y := a.2.1
    have w := t l (by omega) a.2.2.1
    have b := t v y a.2.2.2.1
    rcases s.apart a with ⟨rfl,rfl⟩|o
    · have := h.one
      unfold runValue at this
      unfold lowerAt
      rw [if_pos m,if_neg (Nat.lt_irrefl _)]
      omega
    have := h.rest l v a o
    unfold runValue at this
    unfold lowerAt
    split <;> split <;> omega
  have atZero (l) (a : r.Branch l) : r.lowerAt j l=r.lowerAt j 0 := by
    induction l using Nat.strongRecOn with
    | ind l ih =>
      by_cases z : l=0
      · rw [z]
      obtain ⟨v,p,q,e⟩ := previous r (by omega : 0<l) c.first
      exact (chain v l ⟨p,a.within,q,a.pulse,e⟩).symm.trans
        (ih v p ⟨Nat.lt_trans p a.within,q⟩)
  intro l u v w
  rw [atZero _ (c.tour.steps _ u),atZero _ (c.tour.steps _ w)]

theorem RootRun.unique (h : r.RootRun i j) (t : r.RootRun p q) (c : r.Core)
    (l : 0<k) (b : k<r.len) (u : r.runValue i j k=1)
    (v : r.runValue p q k=1) : i=p ∧ j=q := by
  apply (h.next.apart t.next).resolve_right
  intro o
  obtain ⟨z,a,w,e⟩ := c.good.upper_gap b
  have x := (c.upper_count h.next l b w (.inl e)).trans u
  have y := (c.upper_count t.next l b w (.inl e)).trans v
  have d := c.fixed_other h.next t.next o
  have f := c.fixed_other t.next h.next o.symm
  rw [h.rest p q t.next o] at d
  rw [t.rest i j h.next o.symm] at f
  suffices ∀ z, r.runCount i j z=0 ∨ r.runCount p q z=0 by
    have := this z
    omega
  intro z
  induction z with
  | zero => exact .inl (runCount_zero _ _ _)
  | succ z ih =>
    by_cases m : r.runCount i j z = r.runCount i j (z+1)
    · by_cases n : r.runCount p q z = r.runCount p q (z+1)
      · rw [← m,← n]
        exact ih
      exact .inl (f _ n).2
    exact .inr (d _ m).2

/-- There are at least two distinct interior starting cuts.
The exception requires a step with exactly one strict descendant,
even if the other branches are unrestricted. -/
theorem Core.two_interior_cuts (c : r.Core) (w : ∀ i j, ¬r.Only i j) :
    ∃ j q, 0<j ∧ j<q ∧ q<r.len ∧ r.straight j ∧ r.straight q ∧
      r.FlatLower (r.pulseList 0 r.len) j ∧ r.FlatLower (r.pulseList 0 r.len) q := by
  obtain ⟨i,j,h,_⟩ := c.root_hit (by omega : 0<1) c.bound
  have d : ∃ p q, r.RootRun p q ∧ j≠q := by
    apply Classical.byContradiction
    intro no
    apply c.no_common w h.next
    intro k l b
    obtain ⟨p,q,t,v⟩ := c.root_hit l b
    have f : j=q := Classical.byContradiction (fun z => no ⟨p,q,t,z⟩)
    have a := h.next.1
    have u := t.next.1
    rcases h.next.apart t.next with ⟨rfl,rfl⟩|o
    · exact v
    omega
  obtain ⟨p,q,t,e⟩ := d
  have a := h.next.1
  have u := t.next.1
  obtain l|l := Nat.lt_or_gt_of_ne e
  · exact ⟨j,q,by omega,l,t.next.2.1,h.next.2.2.2.1,t.next.2.2.2.1,h.flat c,t.flat c⟩
  exact ⟨q,j,by omega,l,h.next.2.1,t.next.2.2.2.1,h.next.2.2.2.1,t.flat c,h.flat c⟩

#print axioms Core.two_interior_cuts
#print axioms RootRun.unique
end Morgan.Bank.Road
