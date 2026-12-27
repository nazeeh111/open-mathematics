import FanCharge

/-! A cut at one straight step. Counting charges of whole subtrees
in a prefix detects the two terminal steps even if other branches leave
and reenter the prefix. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {p q x : Nat}

/-- Balance at one coordinate means that the descendants on the opposite
side of the cut have total charge zero. -/
def BalancedAt (r : Road) (x p : Nat) :=
  total (r.signal p) x = if p<x then total (r.signal p) r.len else 0

theorem balanced_iff (r : Road) (x p : Nat) :
    r.BalancedAt x p ↔ r.wind x p=0 := by
  have m : r.paint p≠0 := by
    intro e
    have := unit_paint r p
    rw [e,Int.zero_mul] at this
    omega
  rw [BalancedAt,wind,Int.mul_eq_zero,or_iff_right m,crossing]
  split <;> omega

theorem BalancedAt.tree (b : r.BalancedAt x p) (a : r.Active)
    (l : p<r.len) (s : r.straight p) :
    total (r.subtree p) x =
    if p<x ∧ r.dir p=false then r.weight p else 0 := by
  let f : Nat → Int := fun i => if i=p then r.weight p else 0
  have q : total f x=if p<x then r.weight p else 0 := by
    by_cases h : p<x
    · rw [total_one h (fun i _ e => if_neg e),if_pos h]
      exact if_pos rfl
    rw [if_neg h]
    exact total_nil fun i u => if_neg (by omega)
  rw [total_same (g:=fun j => f j + r.signal p j) (by
    intro j _
    by_cases h : p=j
    · subst j
      simp [f,subtree,signal_off (no_self _ _)]
    simp [f,Ne.symm h,h,subtree]),total_plus,q,b,(a _ l s).2]
  cases d : r.dir p <;> simp [d] <;> split <;> omega

open Classical in
noncomputable def branchPart (r : Road) (p i j : Nat) :=
  if r.Direct p i then r.subtree i j else 0

theorem Good.prefix_branches (g : r.Good) (l : p<r.len) (s : r.straight p)
    (u : x≤r.len) :
    total (r.signal p) x =
      total (fun i => total (r.branchPart p i) x) r.len := by
  rw [total_switch (r.branchPart p)]
  apply total_same
  intro j m
  have b : j<r.len := by omega
  by_cases d : r.transit p j
  · obtain ⟨i,w,e,t⟩ := g.first_branch b d
    rw [signal_on d,total_one w (by
      intro k v y
      by_cases z : r.Direct p k
      · have q : ¬r.touch k j :=
          fun h => y (g.branch_unique l s b v w z e h t)
        simp [branchPart,z,subtree_off q]
      exact if_neg z)]
    simp [branchPart,e,subtree_on t]
  rw [signal_off d]
  symm
  apply total_nil
  intro k v
  by_cases z : r.Direct p k
  · have q : ¬r.touch k j := by
      rintro (rfl|t)
      · exact d z.1
      exact d (z.1.trans t)
    simp [branchPart,z,subtree_off q]
  exact if_neg z

theorem Good.prefix_ports (g : r.Good) (l : p<r.len) (s : r.straight p)
    (a : r.Active) (u : x≤r.len)
    (b : ∀ i, i<r.len → r.Direct p i → r.BalancedAt x i)
    (f : Nat → Int)
    (h : ∀ i, i<r.len → r.Port p i → i<x → f i=r.weight i)
    (z : ∀ i, i<r.len → ¬(r.Port p i ∧ i<x) → f i=0) :
    total (r.signal p) x=total f r.len := by
  rw [g.prefix_branches l s u]
  apply total_same
  intro i m
  by_cases w : r.Direct p i
  · have c : r.branchPart p i=r.subtree i := by funext j;exact if_pos w
    rw [c,(b i m w).tree a m (g.child l m s w.1.2)]
    split
    · next e => exact (h _ m ⟨w,e.2⟩ e.1).symm
    next e => exact (z _ m fun t => e ⟨t.2,t.1.2⟩).symm
  rw [z i m (fun d => w d.1.1)]
  exact total_nil fun _ _ => if_neg w

#print axioms Good.prefix_ports

end Morgan.Bank.Road
