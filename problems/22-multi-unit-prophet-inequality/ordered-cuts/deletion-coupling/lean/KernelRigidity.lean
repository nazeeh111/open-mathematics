import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Prophet58.KernelRigidity

/-- If exactly c rejections preceded a selection, this many precede it after
deleting rejection d (rejection ranks start at one). -/
def beforeAfter (c d : ℕ) : ℕ := if d ≤ c then c - 1 else c

/-- The selection with c rejections before it beats rejection b. -/
noncomputable def race (c b : ℕ) : ℝ := if c < b then 1 else 0

theorem earlier_deletion (c d R : ℕ) (hd : d ≤ R) :
    beforeAfter c d ≤ beforeAfter c R := by
  unfold beforeAfter
  split <;> split <;> omega

theorem short_count {c d R : ℕ} (hc : c ≤ R) (hR : 0 < R) (hd : d ≤ R) :
    beforeAfter c d < R := by
  unfold beforeAfter
  split <;> omega

theorem race_dominance (c d R b : ℕ) (hd : d ≤ R) :
    race (beforeAfter c R) b ≤ race (beforeAfter c d) b := by
  have h := earlier_deletion c d R hd
  unfold race
  split <;> split <;> norm_num
  omega

/-- On a finite sample space of word/deletion pairs, matching last deletion's
race masses forces equality of the short words in their prefix-count
representation at every positive-weight outcome. Here i indexes joint outcomes
and a indexes selections; only total mass, not normalization, is needed. -/
theorem positive_support_rigidity {ι σ : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (c : ι → σ → ℕ) (d : ι → ℕ) (R : ℕ) (hR : 0 < R)
    (hc : ∀ i a, c i a ≤ R) (hd : ∀ i, d i ≤ R)
    (matched : ∀ a b, 0 < b → b < R →
      ∑ i, p i * race (beforeAfter (c i a) (d i)) b =
      ∑ i, p i * race (beforeAfter (c i a) R) b) :
    ∀ i, 0 < p i →
      (fun a => beforeAfter (c i a) (d i)) = (fun a => beforeAfter (c i a) R) := by
  classical
  intro i hpos
  funext a
  change beforeAfter (c i a) (d i) = beforeAfter (c i a) R
  have hle := earlier_deletion (c i a) (d i) R (hd i)
  by_contra hne
  let b := beforeAfter (c i a) R
  have hlt : beforeAfter (c i a) (d i) < b := lt_of_le_of_ne hle hne
  have hb : 0 < b := Nat.zero_lt_of_lt hlt
  have hbR : b < R := short_count (hc i a) hR (le_refl R)
  let diff := fun j => p j * race (beforeAfter (c j a) (d j)) b -
    p j * race (beforeAfter (c j a) R) b
  have hnon : ∀ j, 0 ≤ diff j := fun j =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (race_dominance _ _ _ _ (hd j)) (hp j))
  have hsum : ∑ j, diff j = 0 := by
    dsimp [diff]
    rw [Finset.sum_sub_distrib, matched a b hb hbR, sub_self]
  have hpoint : diff i ≤ ∑ j, diff j :=
    Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
  have hr : race (beforeAfter (c i a) (d i)) b = 1 := if_pos hlt
  have hz : race (beforeAfter (c i a) R) b = 0 := if_neg (lt_irrefl b)
  simp [diff, hr, hz, hsum] at hpoint
  linarith

#print axioms positive_support_rigidity

end Prophet58.KernelRigidity
