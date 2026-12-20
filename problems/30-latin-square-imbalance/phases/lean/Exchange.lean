import Prolong

/-! Trades that interchange entries in two rows on a set of symbols.
The condition on the symbol permutation also allows disjoint cycles
of lengths other than two. -/
namespace Balance.Phases.Exchange

variable {X : Type*} [DecidableEq X] (P : X → X → X) (i j : X) (B : Set X)
variable [DecidablePred (· ∈ B)]

def trade (r y : X) : X := if y ∈ B then P (Equiv.swap i j r) y else P r y

theorem latin [Fintype X] (hp : Latin P) (g : Equiv.Perm X)
    (hc : ∀ y, g y ∈ B ↔ y ∈ B)
    (hf : ∀ y ∈ B, P j y = P i (g y))
    (hr : ∀ y ∈ B, P i y = P j (g y)) :
    Latin (trade P i j B) := by
  have perm (r : X) (h : ∀ y ∈ B, P (Equiv.swap i j r) y = P r (g y)) :
      Function.Bijective (trade P i j B r) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    unfold trade at he
    by_cases u : a ∈ B <;> by_cases v : b ∈ B
    · rw [if_pos u, if_pos v] at he
      exact (hp.1 _).injective he
    · rw [if_pos u, if_neg v, h a u] at he
      exact False.elim (v ((hp.1 r).injective he ▸ (hc a).mpr u))
    · rw [if_neg u, if_pos v, h b v] at he
      exact False.elim (u (((hp.1 r).injective he).symm ▸ (hc b).mpr v))
    · rw [if_neg u, if_neg v] at he
      exact (hp.1 r).injective he
  constructor
  · intro r
    by_cases h : r = i
    · subst r
      apply perm
      rw [Equiv.swap_apply_left]
      exact hf
    by_cases k : r = j
    · subst r
      apply perm
      rw [Equiv.swap_apply_right]
      exact hr
    · have eq : trade P i j B r = P r := by
        funext y
        simp only [trade, Equiv.swap_apply_of_ne_of_ne h k, ite_self]
      rw [eq]
      exact hp.1 r
  · intro y
    by_cases h : y ∈ B
    · simp only [trade, if_pos h]
      exact (hp.2 y).comp (Equiv.swap i j).bijective
    · simp only [trade, if_neg h]
      exact hp.2 y

variable [Fintype X]

def distance (q : X → ℤ) (r t : X) : ℤ := ∑ y, |q (P r y) - q (P t y)|

theorem conserve (q : X → ℤ) (t : X) (hi : t ≠ i) (hj : t ≠ j) :
    distance (trade P i j B) q i t + distance (trade P i j B) q j t =
    distance P q i t + distance P q j t := by
  simp only [distance, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ∈ B
  · simp only [trade, if_pos h, Equiv.swap_apply_of_ne_of_ne hi hj,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  · simp only [trade, if_neg h]

theorem overlap (a b c d : ℤ) (h : a ≤ b) (k : c ≤ d) :
    |a-d| + |b-c| - (|a-c| + |b-d|) = 2 * max 0 (min b d - max a c) := by
  simp only [abs_eq_max_neg]
  omega

theorem increase (b y : ℤ) (hy : 0 < y) :
    let A := b - 2*y
    let B' := b + 2*y - 1
    let C := b - 4*y
    let D := b + 4*y - 1
    |A-D| + |B'-C| - (|A-C| + |B'-D|) = 8*y-2 := by
  dsimp
  rw [overlap _ _ _ _ (by omega) (by omega)]
  omega

end Balance.Phases.Exchange
