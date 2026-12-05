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

/-- For the ordered-cut rectangle, let f be its prefix cost minus the
canonical prefix cost and x its race probabilities minus canonical races.
Subtracting the canonical equalizer from the two predecessor costs gives the
displayed inequalities, with x indexed from zero. Terminal benchmark
performance forces every race difference in the rectangle to vanish. -/
theorem tight_rectangle_races (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (f x : ℕ → ℕ → ℝ) (k m : ℕ)
    (left : ∀ b ≤ m, f 0 b = 0) (bottom : ∀ a ≤ k, f a 0 = 0)
    (selectEdge : ∀ a < k, ∀ b < m,
      f (a+1) (b+1) ≤ f a (b+1) + (1-q) * x a b)
    (rejectEdge : ∀ a < k, ∀ b < m,
      f (a+1) (b+1) ≤ f (a+1) b - q * x a b)
    (terminal : 0 ≤ f k m) :
    ∀ a < k, ∀ b < m, x a b = 0 := by
  have avg (a b : ℕ) (ha : a < k) (hb : b < m) :
      f (a+1) (b+1) ≤ q * f a (b+1) + (1-q) * f (a+1) b := by
    have s := mul_le_mul_of_nonneg_left (selectEdge a ha b hb) hq.le
    have t := mul_le_mul_of_nonneg_left (rejectEdge a ha b hb) (sub_nonneg.mpr hq'.le)
    linarith only [s, t]
  have upper : ∀ i ≤ k, ∀ j ≤ m, f i j ≤ 0 := by
    intro i
    induction i with
    | zero => intro _ j hj; exact (left j hj).le
    | succ i ih =>
      intro hi j
      induction j with
      | zero => intro _; exact (bottom (i+1) hi).le
      | succ j jh =>
        intro hj
        have h1 := ih (by omega) (j+1) hj
        have h2 := jh (by omega)
        exact (avg i j (by omega) (by omega)).trans (add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hq.le h1)
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq'.le) h2))
  have recover : ∀ i ≤ k, ∀ j ≤ m, 0 ≤ f i j →
      ∀ a < i, ∀ b < j, x a b = 0 := by
    intro i
    induction i with
    | zero => intro _ _ _ _ _ ha; omega
    | succ i ih =>
      intro hi j
      induction j with
      | zero => intro _ _ _ _ _ hb; omega
      | succ j jh =>
        intro hj hf a ha b hb
        have h1 := upper i (by omega) (j+1) hj
        have h2 := upper (i+1) hi j (by omega)
        have mean := (avg i j (by omega) (by omega))
        have z1 : f i (j+1) = 0 := by
          by_contra hn
          have hneg := mul_neg_of_pos_of_neg hq (lt_of_le_of_ne h1 hn)
          have hnon := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq'.le) h2
          linarith only [hf, mean, hneg, hnon]
        have z2 : f (i+1) j = 0 := by
          rw [z1, mul_zero, zero_add] at mean
          by_contra hn
          have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hq') (lt_of_le_of_ne h2 hn)
          linarith only [hf, mean, hneg]
        by_cases ai : a < i
        · exact ih (by omega) (j+1) hj z1.ge a ai b hb
        by_cases bj : b < j
        · exact jh (by omega) z2.ge a ha b bj
        have ea : a = i := by omega
        have eb : b = j := by omega
        subst a; subst b
        have hs := selectEdge i (by omega) j (by omega)
        have ht := rejectEdge i (by omega) j (by omega)
        rw [z1, zero_add] at hs
        rw [z2, zero_sub] at ht
        exact le_antisymm
          (nonpos_of_mul_nonpos_right (by linarith only [ht, hf]) hq)
          (nonneg_of_mul_nonneg_right (hf.trans hs) (sub_pos.mpr hq'))
  exact recover k (le_refl k) m (le_refl m) terminal

#print axioms tight_rectangle_races
#print axioms positive_support_rigidity

end Prophet58.KernelRigidity
