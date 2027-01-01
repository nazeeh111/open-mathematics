import Direct.RepeatFamilies
import Direct.RepeatContracts
import Mathlib.Algebra.BigOperators.Fin

/-!
# From costs at prefixes to the list count

The class at a prefix carries one unit of mass per object. Its histogram
records the last free set of each object, which may differ even within
this class. At the next position we shrink these sets and split by the
next symbol. The resulting classes can be charged for their tails by
induction. At length zero, uniqueness leaves at most one unit of mass.
-/

open Finset Real
noncomputable section
namespace Direct.Repetition.Lists

namespace Telescope

variable (I : Type) [DecidableEq I]
variable {J A : Type} [Fintype J] [DecidableEq J]

theorem hist_nonneg (U : Finset A) (S : A → Finset I) (s : Finset I) :
    0 ≤ hist U S s := by
  unfold hist
  refine sum_nonneg fun _ _ => ?_
  split <;> simp

theorem hist_support (U : Finset A) (S : A → Finset I) (s : Finset I)
    (hs : 0 < hist U S s) : ∃ a ∈ U, S a = s := by
  unfold hist at hs
  obtain ⟨a, ha, h⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  exact ⟨a, ha, by_contra fun hne => h (if_neg hne)⟩

variable [Fintype I]

theorem hist_mass (U : Finset A) (S : A → Finset I) :
    (∑ s, hist U S s) = U.card := by
  unfold hist
  rw [sum_comm]
  simp

/-- Charge a first symbol costing `l` bits and tails costing `d` bits.
The same table `p` is used throughout the current prefix class. -/
theorem extend (hsplit : SplitBound I) (hshrink : ShrinkBound I)
    (U : Finset A) (R S : A → Finset I) (v : A → J)
    (p : J → Finset I → ℝ) (l d : ℕ)
    (hS : ∀ a ∈ U, S a ⊆ R a)
    (h0 : ∀ j x, 0 ≤ p j x) (h1 : ∀ x, (∑ j, p j x) ≤ 1)
    (hpass : ∀ a ∈ U, 1 ≤ (2 : ℝ)^l * avg (S a) (p (v a)))
    (tail : ∀ j, 0 ≤ cost (hist (U.filter fun a => v a = j) S) +
      (2 * (d : ℝ) * log 2) * (U.filter fun a => v a = j).card) :
    0 ≤ cost (hist U R) + (2 * ((l + d : ℕ) : ℝ) * log 2) * U.card := by
  let V (j : J) := U.filter fun a => v a = j
  have success (j : J) (s : Finset I) (hs : 0 < hist (V j) S s) :
      1 ≤ (2 : ℝ)^l * avg s (p j) := by
    obtain ⟨a, ha, rfl⟩ := hist_support I (V j) S s hs
    obtain ⟨ha', rfl⟩ := mem_filter.mp ha
    exact hpass a ha'
  have step := hsplit J p (fun j => hist (V j) S) l h0 h1
    (fun j => hist_nonneg I (V j) S) success
  have partition : (fun s => ∑ j, hist (V j) S s) = hist U S := by
    funext s
    exact sum_fiberwise U v fun a => if S a = s then (1 : ℝ) else 0
  rw [partition, hist_mass I] at step
  have mass : (∑ j, ((V j).card : ℝ)) = U.card := by
    simpa [V] using sum_fiberwise U v (fun _ => (1 : ℝ))
  have summed := sum_nonneg (s := univ) (fun j _ => tail j)
  rw [sum_add_distrib, ← mul_sum, mass] at summed
  have shrink := hshrink A U R S hS
  calc
    _ ≤ _ := summed
    _ ≤ cost (hist U R) + (2 * (l : ℝ) * log 2) * U.card + (2 * (d : ℝ) * log 2) * U.card :=
      add_le_add_right (step.trans (add_le_add_right shrink _)) _
    _ = _ := by rw [Nat.cast_add]; ring

/-- At any prefix, the unused positions pay for the negative part of
the current cost. The starting free sets `R` may contain slack. -/
theorem prefix_cost (hsplit : SplitBound I) (hshrink : ShrinkBound I) (hend : EndBounds I)
    (U : Finset A) (R : A → Finset I) (t : ℕ)
    (w : A → Fin t → J) (S : A → Fin t → Finset I)
    (p : A → Fin t → J → Finset I → ℝ) (l : Fin t → ℕ)
    (hinj : ∀ a ∈ U, ∀ b ∈ U, (∀ h, w a h = w b h) → a = b)
    (hprefix : ∀ a ∈ U, ∀ b ∈ U, ∀ h, (∀ k, k < h → w a k = w b k) → p a h = p b h)
    (h0 : ∀ a ∈ U, ∀ h j x, 0 ≤ p a h j x)
    (h1 : ∀ a ∈ U, ∀ h x, (∑ j, p a h j x) ≤ 1)
    (hS : ∀ a ∈ U, ∀ h k, h ≤ k → S a k ⊆ S a h)
    (hpass : ∀ a ∈ U, ∀ h, 1 ≤ (2 : ℝ)^(l h) * avg (S a h) (p a h (w a h)))
    (hR : ∀ a ∈ U, ∀ h, S a h ⊆ R a) :
    0 ≤ cost (hist U R) + (2 * ((∑ h, l h : ℕ) : ℝ) * log 2) * U.card := by
  induction t generalizing U R with
  | zero =>
    have small : U.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hinj a ha b hb fun h => Fin.elim0 h
    have mass : (∑ s, hist U R s) ≤ 1 := by
      rw [hist_mass I, ← Nat.cast_one (R := ℝ)]
      exact Nat.cast_le.mpr small
    simpa using hend.lower _ (hist_nonneg I U R) mass
  | succ t ih =>
    obtain hU | ⟨a₀, ha₀⟩ := U.eq_empty_or_nonempty
    · simp [hU, cost, hist]
    rw [Fin.sum_univ_succ]
    refine extend I hsplit hshrink U R (fun a => S a 0) (fun a => w a 0) (p a₀ 0)
      (l 0) (∑ h : Fin t, l h.succ) (fun a ha => hR a ha 0)
      (h0 a₀ ha₀ 0) (h1 a₀ ha₀ 0) ?_ ?_
    · intro a ha
      rw [hprefix a₀ ha₀ a ha 0 (fun k hk => (Fin.not_lt_zero k hk).elim)]
      exact hpass a ha 0
    · intro j
      refine ih _ _ (fun a h => w a h.succ) (fun a h => S a h.succ)
        (fun a h => p a h.succ) (fun h => l h.succ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro a ha b hb heq
        apply hinj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
        intro k
        cases k using Fin.cases with
        | zero => exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        | succ k => exact heq k
      · intro a ha b hb h heq
        apply hprefix a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h.succ
        intro k hk
        cases k using Fin.cases with
        | zero => exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        | succ k => exact heq k (Fin.succ_lt_succ_iff.mp hk)
      · exact fun a ha h => h0 a (mem_filter.mp ha).1 h.succ
      · exact fun a ha h => h1 a (mem_filter.mp ha).1 h.succ
      · exact fun a ha h k hk =>
          hS a (mem_filter.mp ha).1 h.succ k.succ (Fin.succ_le_succ_iff.mpr hk)
      · exact fun a ha h => hpass a (mem_filter.mp ha).1 h.succ
      · exact fun a ha h => hS a (mem_filter.mp ha).1 0 h.succ (Fin.zero_le _)

/-- Cancel the positive total mass and convert logarithms back to bits. -/
theorem count_of_costs (m b d : ℕ) (c : ℝ) (hm : 0 < (m : ℝ))
    (lo : 0 ≤ c + (2 * (d : ℝ) * log 2) * m)
    (hi : c ≤ (m : ℝ) * (3 * (b : ℝ) * log 2 - log m)) :
    m ≤ 2^(3 * b + 2 * d) := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (log_le_log_iff hm (pow_pos zero_lt_two _)).mp
  simp only [log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_left hm).mp
  apply sub_nonneg.mp
  calc
    _ ≤ _ := lo
    _ ≤ (m : ℝ) * (3 * (b : ℝ) * log 2 - log m) + (2 * (d : ℝ) * log 2) * m :=
      add_le_add_right hi _
    _ = _ := by ring

end Telescope

open Telescope in
theorem telescope_count (I : Type) [DecidableEq I] [Fintype I]
    (h1 : SplitBound I) (h2 : ShrinkBound I) (h3 : EndBounds I) : ListCounting I := by
  classical
  intro J A _ U t w S p l hinj hprefix h0 hp hS hpass
  obtain hU | hU := U.eq_empty_or_nonempty
  · simp [hU]
  let R : A → Finset I := fun _ => univ
  have hm : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  have lo := prefix_cost I h1 h2 h3 U R t w S p l hinj hprefix h0 hp hS hpass
    (fun _ _ _ => subset_univ _)
  have hi := h3.upper (hist U R) (hist_nonneg I U R) U.card hm (hist_mass I U R)
  exact count_of_costs U.card (Fintype.card I) (∑ h, l h) (cost (hist U R)) hm lo hi

end Direct.Repetition.Lists
