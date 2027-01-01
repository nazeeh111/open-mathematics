import BlockPartition

/-! A block controls the charge in every surviving subtree, including
subtrees whose roots lie outside the block. Charges are measured before
changing any signs. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {v : List Nat} {x p q : Nat}

/-- The charge in the subtree of p, restricted to steps i through j. -/
def atBlock (r : Road) (i j p : Nat) : Int :=
  total (r.subtree p) (j+1) - total (r.subtree p) i

theorem Active.subtree_prefix (a : r.Active) (s : r.Branch p) (k : Nat) :
    total (r.subtree p) k =
      r.signedCut k p + if p<k ∧ r.dir p=false then r.weight p else 0 := by
  induction k with
  | zero => simp [signedCut,total,wind_zero]
  | succ k ih =>
    have q := a.step_value s.within s.pulse k
    rw [total_step,ih]
    by_cases e : p=k
    · subst k
      rw [subtree_on (.inl rfl),signal_off (no_self r p)] at q
      rw [subtree_on (.inl rfl)]
      cases t : r.dir p <;> simp [t] at q ⊢ <;> omega
    have w : r.subtree p k = r.signal p k := by simp [subtree,e]
    rw [w] at q ⊢
    simp only [show p<k+1 ↔ p<k by omega]
    split at q <;> omega

theorem Active.lower_prefix (a : r.Active) (s : r.Branch p) (k : Nat) :
    total (r.subtree p) k =
      r.paint p * r.lowerAt k p + if p<k ∧ r.dir p=true then r.weight p else 0 := by
  rw [a.subtree_prefix s,signedCut,lowerAt,Int.mul_sub,weight_eq]
  cases t : r.dir p <;> by_cases b : p<k <;> simp [b,t,Int.neg_mul] <;> omega

/-- The same formula applies to every block. The only distinction
is whether the lower value drops by one. -/
theorem DivisionBlock.charge (b : r.DivisionBlock v i j) (d : r.Tour x v)
    (c : r.Core) (t : r.TipIn v q) (u : p∈v) :
    r.atBlock i j p =
      (if (i≤p ∧ p≤j) ∧ r.dir p=true then r.weight p else 0) -
        (if i≤q ∧ q≤j then r.paint p else 0) := by
  have l := b.order
  rw [atBlock,c.active.lower_prefix (d.steps p u),c.active.lower_prefix (d.steps p u),
    b.stop _ u _ t.1,b.start _ u _ t.1,b.drop d c t,Int.mul_sub]
  cases k : r.dir p <;> by_cases h : i≤q ∧ q≤j <;>
    simp [h] <;> (repeat' split) <;> omega

theorem DivisionBlock.ordinary (b : r.DivisionBlock v i j) (d : r.Tour x v)
    (c : r.Core) (t : r.TipIn v q) (e : ¬(i≤q ∧ q≤j)) (u : p∈v) :
    r.atBlock i j p =
      if (i≤p ∧ p≤j) ∧ r.dir p=true then r.weight p else 0 := by
  rw [b.charge d c t u,if_neg e,Int.sub_zero]

theorem BlockPartition.outer_charge (h : r.BlockPartition v i j) (d : r.Tour x v)
    (c : r.Core) (u : p∈v) (e : ¬(i≤p ∧ p≤j)) :
    r.atBlock i j p = -r.paint p := by
  obtain ⟨q,t⟩ := h.exists_leaf
  rw [h.center.charge d c t u,if_pos (h.leaves q t),if_neg (fun a => e a.1),Int.zero_sub]

#print axioms DivisionBlock.charge
#print axioms BlockPartition.outer_charge
end Morgan.Bank.Road
