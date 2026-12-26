import TwinLetters

namespace Morgan.Bank.Road
open Comb Arches DiskWords

variable {r : Road} {i j k : Nat}

theorem coordinate (r : Road) (i : Nat) :
    2*r.lo (r.ix i) ≤ r.doubled.lo i ∧ r.doubled.lo i ≤ 2*r.lo (r.ix i)+1 ∧
    2*r.hi (r.ix i) ≤ r.doubled.hi i ∧ r.doubled.hi i ≤ 2*r.hi (r.ix i)+1 :=
  side_twin _ _ _

theorem Good.projects (g : r.Good) (a : r.doubled.contains i j)
    (d : r.ix i ≠ r.ix j) : r.contains (r.ix i) (r.ix j) := by
  have x := coordinate r i
  have y := coordinate r j
  have z (p q : Bool) := g.ne (a:=p) (b:=q) (ix_limit ..) (ix_limit ..) (.inl d)
  have := z true true
  have := z true false
  have := z false true
  have := z false false
  unfold contains at a ⊢
  unfold lo hi at x y a ⊢
  omega

theorem first (r : Road) : r.ix 0=0 := if_pos (Nat.zero_le _)
theorem final (r : Road) : r.ix r.last=0 := by
  unfold ix last
  rw [if_neg (by omega),Nat.sub_self]

theorem Good.inner (g : r.Good) (l : i ≤ r.last) (w : j ≤ r.last) (n : i≠j)
    (e : r.ix i = r.ix j) (p : r.doubled.dir i=true) : r.doubled.contains j i := by
  have f : r.phase i = r.face (r.ix i) := by
    rw [← g.dual_side]
    unfold side
    rw [p,g.dual_face]
    simp
  have d := g.ne (a:=false) (b:=true) (ix_limit r i) (ix_limit r i) (.inr (by decide))
  simp only [contains,lo,hi,doubled,opposite_phase l w n e,← e]
  exact inner_copy d f

theorem Good.both (g : r.Good) (a : r.root 0) (p : r.dir 0=false) :
    r.doubled.root 0 ∧ ∀ i, 0 < i → i ≤ r.last → ¬r.doubled.contains i r.last := by
  have u : r.doubled.dir r.last = true := by
    simp [doubled,show ¬ r.last ≤ r.len by unfold last; omega,p]
  constructor
  · intro i l d
    change i≤r.last at l
    by_cases e : r.ix i = r.ix 0
    · rw [first] at e
      have f : i=0 ∨ i=r.last := by unfold ix at e; split at e <;> omega
      rcases f with rfl|rfl
      · exact Nat.lt_irrefl _ d.1
      have q := g.inner (Nat.le_refl r.last) (Nat.zero_le _)
        (by unfold last; omega) ((final r).trans (first r).symm) u
      exact Nat.lt_asymm d.1 q.1
    have t := g.projects d e
    rw [first] at t
    exact a _ (ix_limit ..) t
  intro i l h d
  by_cases e : r.ix i = r.ix r.last
  · rw [final] at e
    have f : i=r.last := by unfold ix at e; split at e <;> omega
    subst i
    exact Nat.lt_irrefl _ d.1
  have t := g.projects d e
  rw [final] at t
  exact a _ (ix_limit ..) t

theorem Good.tip_exists (g : r.Good) (p : r.dir 0=false) :
    ∃ k, 0 < k ∧ k ≤ r.last ∧ r.doubled.leaf k ∧ r.doubled.dir k=true := by
  obtain ⟨k,l,d⟩ := minimum (fun x => r.doubled.hi x - r.doubled.lo x)
    (show 0 < r.last+1 by omega)
  have w : r.doubled.leaf k := by
    intro i h a
    have e := d i (Nat.lt_succ_of_le h)
    have f := g.double.order h
    unfold contains at a
    omega
  have u : r.doubled.dir k = true := by
    have e : r.ix (r.last-k) = r.ix k := by
      unfold ix
      unfold last at l ⊢
      (repeat' split) <;> omega
    have b : r.doubled.dir (r.last-k) = !r.doubled.dir k := by
      simp only [doubled]
      rw [Nat.sub_sub_self (by omega)]
      unfold last at l ⊢
      by_cases c : k ≤ r.len
      · rw [if_neg (by omega),if_pos c]
      rw [if_pos (by omega),if_neg c,Bool.not_not]
    cases q : r.doubled.dir k
    · rw [q] at b
      exact (w (r.last-k) (Nat.sub_le _ _) (g.inner (Nat.sub_le _ _) (by omega)
        (show r.last-k ≠ k by unfold last; omega) e b)).elim
    rfl
  refine ⟨k,?_,by omega,w,u⟩
  by_cases z : k=0
  · subst k; simp [doubled,p] at u
  omega

end Morgan.Bank.Road
