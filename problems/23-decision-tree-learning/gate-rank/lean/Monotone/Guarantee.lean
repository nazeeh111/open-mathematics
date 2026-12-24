import Monotone.Learn
import Monotone.Assembly

/-! Dyadic accuracy and total expanded size. The hypotheses separate
the abstract candidate builder and the local construction of a fresh
plan from the verified comparison and cutoff. -/

namespace CubeTree
open Tree

def horizon (l e : ℕ) := 3 * (7 * l + e)

lemma dyadic (l e : ℕ) :
    2^e * (3^(horizon l e) * 2^(7*l)) ≤ 4^horizon l e := by
  have h : (3^3 * 2 : ℕ) ^ (7*l+e) ≤ (4^3 : ℕ) ^ (7*l+e) :=
    Nat.pow_le_pow_left (by decide : (3^3 * 2 : ℕ) ≤ 4^3) _
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_add 2] at h
  unfold horizon
  calc
    _ = 3^(3*(7*l+e)) * (2^(7*l) * 2^e) := by ring
    _ ≤ _ := h

variable {I : Type} [DecidableEq I] [Fintype I] {t ref : Tree I}
  {f : (I → Bool) → Bool} {l e s r k c : ℕ}

theorem accuracy (fresh : t.fresh) (cost : t.rank ≤ 7*l)
    (good : ∀ x, t.long x (horizon l e) = false → t.eval x = f x) :
    (t.cap (horizon l e)).leaves ≤ 2^(horizon l e) ∧
    2^e * ((t.cap (horizon l e)).bad f).card ≤ Fintype.card (I → Bool) := by
  obtain ⟨size,vol⟩ := Tree.compile _ _ fresh f good
  refine ⟨size,?_⟩
  let d := horizon l e
  let N := Fintype.card (I → Bool)
  let A := ((t.cap d).bad f).card
  have b : 2^t.rank ≤ 2^(7*l) := Nat.pow_le_pow_right (by decide) cost
  have h : 4^d * (2^e * A) ≤ 4^d * N := by
    calc
      _ = 2^e * (4^d * A) := by ring
      _ ≤ 2^e * (3^d * 2^t.rank * N) := Nat.mul_le_mul_left _ vol
      _ ≤ 2^e * (3^d * 2^(7*l) * N) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
      _ = 2^e * (3^d * 2^(7*l)) * N := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (dyadic l e)
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- A size comparator, a consistent builder, and a legal assembly.
The accuracy statement concerns the true oracle and counts occurrences. -/
theorem learner {is : List I} {build : Builder I}
    (inc : Up f) (real : ∀ x, ref.eval x = f x) (small : ref.leaves ≤ s)
    (bits : s ≤ 2^l) (all : ∀ i, i ∈ is) (sound : SoundBuilder f s build)
    (base : r ≤ ref.rank) (hr : 2 ≤ r) (hc : c ≤ 2) (steps : Assembly r c k t)
    (weight : k ≤ r) (fresh : t.fresh)
    (early : ∀ x, t.long x (horizon l e) = false → t.eval x = learn is f build s [] x) :
    (t.cap (horizon l e)).leaves ≤ 2^(horizon l e) ∧
    2^e * ((t.cap (horizon l e)).bad f).card ≤ Fintype.card (I → Bool) := by
  have eq := exact_loop inc real small all sound
  rw [eq] at early
  have smallRank : ref.rank ≤ l := by
    by_contra! h
    have strict : (2 : ℕ)^l < 2^ref.rank := Nat.pow_lt_pow_right (by decide) h
    exact (Nat.not_le_of_lt strict ((size_rank ref).trans (small.trans bits)))
  exact accuracy fresh ((tree_bound hr hc steps weight).trans
    (Nat.mul_le_mul_left _ (base.trans smallRank))) early

end CubeTree
