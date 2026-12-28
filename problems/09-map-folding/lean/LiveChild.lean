import WiderBranch

/-! When every negative child is on the same side of a cut
as its parent, any nonzero coordinate comes from a child. This
statement is independent of the position of the cut. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p h x y : Nat}

theorem Core.live_child (c : r.Core) (l : h<r.len) (w : r.straight h)
    (b : x≤r.len) (nz : r.wind x h≠0)
    (same : ∀ j, j<r.len → r.Port h j → (j<x ↔ h<x)) :
    ∃ j, j<r.len ∧ r.Direct h j ∧ r.wind x j≠0 := by
  classical
  apply Classical.byContradiction
  intro no
  have ok : ∀ j, j<r.len → r.Direct h j → r.BalancedAt x j := by
    intro j u d
    exact (balanced_iff _ _ _).mpr (Classical.byContradiction fun a => no ⟨j,u,d,a⟩)
  apply nz
  rw [← balanced_iff,BalancedAt]
  by_cases q : h<x
  · let f : Nat → Int := fun j => if r.Port h j then r.weight j else 0
    have z := c.good.prefix_ports l w c.active b ok f
      (fun _ _ d _ => if_pos d) (fun j u a => if_neg (fun d => a ⟨d,(same j u d).mpr q⟩))
    rw [if_pos q,z,(c.active _ l w).2]
    exact c.good.collect_charge l w c.active f
      (fun _ _ d => if_pos d) (fun _ _ d => if_neg d)
  have z := c.good.prefix_ports l w c.active b ok (fun _ => 0)
    (fun j u d g => (q ((same _ u d).mp g)).elim) (fun _ _ _ => rfl)
  rw [if_neg q,z,total_nil (fun _ _ => rfl)]

theorem LastInside.different (a : r.LastInside p x h) (c : r.Core) (b : x≤r.len)
    (s : ∀ j, j<r.len → r.Port h j → (j<x ↔ h<x)) :
    ∃ y, r.Escape p h y ∧ r.wind x y≠0 := by
  obtain ⟨j,l,d,n⟩ := c.live_child a.bound a.mark b a.value s
  exact ⟨j,⟨a.bound,l,a.mark,d,a.live,fun v => n (a.finish _ l d v)⟩,n⟩

#print axioms Core.live_child
#print axioms LastInside.different

end Morgan.Bank.Road
