import Direct.SectionMask
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The gap between zero and a positive comparison probability

A pair of internal seeds `h,h'` yields the two internal words `h,mix h h'`.
The exterior word consists of a shared part `s` and an independent part `u`.
The two sides use the same `s` but independent `u,u'`. All probability
inequalities are stated as counts with denominators cleared.

A full-rank fraction at least `1/R` gives a fraction at least `1/R²`
of full-rank pairs, even when many exterior positions are shared.
-/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Section.Mask

variable {H C I J S U : Type} [Fintype J]

theorem injective_of_full {P : Matrix J J ℚ} (full : rowRank P = Fintype.card J) :
    Function.Injective P.vecMulLinear := by
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  rw [range_vecMulLinear]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact full

theorem pair_rank_eq_of_full (k : ℕ) (L M : C → Matrix I J ℚ) {P Q : Matrix J J ℚ}
    (hP : rowRank P = Fintype.card J) (hQ : rowRank Q = Fintype.card J) :
    rowRank (pair (observed k L P) (observed k M Q)) =
      rowRank (pair (filtered k L) (filtered k M)) :=
  pair_rank_eq_of_injOn k (injective_of_full hP).injOn (injective_of_full hQ).injOn

/-- The internal comparison has a witnessing pair of seeds. This is independent
of the exterior mask and the particular exterior matrices. -/
def Positive (k : ℕ) (L : H → C → Matrix I J ℚ) (mix : H → H → H) : Prop :=
  ∃ h h', k < rowRank (pair (filtered k (L h)) (filtered k (L (mix h h'))))

theorem positive_iff_of_filtered_eq {k : ℕ} {L : H → C → Matrix I J ℚ}
    {f g : H → H → H} (he : ∀ h h', filtered k (L (f h h')) = filtered k (L (g h h'))) :
    Positive k L f ↔ Positive k L g := by
  simp only [Positive, he]

theorem not_positive_self {k : ℕ} {L : H → C → Matrix I J ℚ}
    (cap : ∀ h, rowRank (stack (L h)) ≤ k) : ¬ Positive k L (fun h _ => h) := by
  rintro ⟨h, _, high⟩
  rw [rowRank_pair_self] at high
  exact Nat.not_lt_of_ge ((rowRank_filtered_le k _).trans (cap h)) high

variable [Fintype U]

/-- The full-rank exterior words in a single fiber of the shared positions. -/
def good (P : U → Matrix J J ℚ) : Finset U :=
  univ.filter fun u => rowRank (P u) = Fintype.card J

/-- The pairs passing the strict rank test within that fiber. -/
def hits (k : ℕ) (L M : C → Matrix I J ℚ) (P : U → Matrix J J ℚ) : Finset (U × U) :=
  univ.filter fun z => k < rowRank (pair (observed k L (P z.1)) (observed k M (P z.2)))

theorem good_square_le_hits {k : ℕ} {L M : C → Matrix I J ℚ}
    (high : k < rowRank (pair (filtered k L) (filtered k M))) (P : U → Matrix J J ℚ) :
    (good P).card ^ 2 ≤ (hits k L M P).card := by
  rw [sq, ← card_product]
  apply card_le_card
  rintro ⟨u, v⟩ huv
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  change k < rowRank (pair (observed k L (P u)) (observed k M (P v)))
  rw [pair_rank_eq_of_full k L M (mem_filter.mp hu).2 (mem_filter.mp hv).2]
  exact high

variable [Fintype S] [Fintype H]

/-- Number of successful draws, with each ordered seed tuple counted once. -/
def count (k : ℕ) (L : H → C → Matrix I J ℚ) (mix : H → H → H)
    (P : S → U → Matrix J J ℚ) : ℕ :=
  ∑ h, ∑ h', ∑ s, (hits k (L h) (L (mix h h')) (P s)).card

theorem count_zero_of_not_positive {k : ℕ} {L : H → C → Matrix I J ℚ} {mix : H → H → H}
    (cap : ∀ h, rowRank (stack (L h)) ≤ k) (no : ¬ Positive k L mix)
    (P : S → U → Matrix J J ℚ) : count k L mix P = 0 := by
  apply sum_eq_zero
  intro h _
  apply sum_eq_zero
  intro h' _
  apply sum_eq_zero
  intro s _
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  rintro ⟨u, v⟩ mem
  have high := (mem_filter.mp mem).2
  exact no ⟨h, h', high.trans_le (pair_rank_le (cap _) (cap _) (P s u) (P s v))⟩

theorem squares_le_count {k : ℕ} {L : H → C → Matrix I J ℚ} {mix : H → H → H}
    (yes : Positive k L mix) (P : S → U → Matrix J J ℚ) :
    (∑ s, (good (P s)).card ^ 2) ≤ count k L mix P := by
  obtain ⟨h, h', high⟩ := yes
  calc
    _ ≤ ∑ s, (hits k (L h) (L (mix h h')) (P s)).card :=
      sum_le_sum fun s _ => good_square_le_hits high (P s)
    _ ≤ ∑ x, ∑ s, (hits k (L h) (L (mix h x)) (P s)).card :=
      single_le_sum (f := fun x => ∑ s, (hits k (L h) (L (mix h x)) (P s)).card)
        (fun _ _ => Nat.zero_le _) (mem_univ h')
    _ ≤ count k L mix P :=
      single_le_sum (f := fun x => ∑ y, ∑ s, (hits k (L x) (L (mix x y)) (P s)).card)
        (fun _ _ => Nat.zero_le _) (mem_univ h)

variable [Nonempty S]

/-- Squaring the density bound is valid for conditional independent draws
by Cauchy–Schwarz on the counts over shared seeds. -/
theorem shared_square {R : ℕ} (a : S → ℕ) (u : ℕ)
    (dense : Fintype.card S * u ≤ R * ∑ s, a s) :
    Fintype.card S * (u * u) ≤ R ^ 2 * ∑ s, a s ^ 2 := by
  have cs : (∑ s, a s) ^ 2 ≤ Fintype.card S * ∑ s, a s ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) a
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := S))
  calc
    _ = (Fintype.card S * u) ^ 2 := by rw [mul_pow, sq, sq, Nat.mul_assoc]
    _ ≤ (R * ∑ s, a s) ^ 2 := Nat.pow_le_pow_left dense _
    _ = R ^ 2 * (∑ s, a s) ^ 2 := mul_pow _ _ _
    _ ≤ R ^ 2 * (Fintype.card S * ∑ s, a s ^ 2) := Nat.mul_le_mul_left _ cs
    _ = _ := Nat.mul_left_comm _ _ _

theorem count_lower {k R : ℕ} {L : H → C → Matrix I J ℚ} {mix : H → H → H}
    {P : S → U → Matrix J J ℚ}
    (dense : Fintype.card (S × U) ≤ R * ∑ s, (good (P s)).card)
    (yes : Positive k L mix) :
    Fintype.card (H × H × S × U × U) ≤ (Fintype.card H * R) ^ 2 * count k L mix P := by
  rw [Fintype.card_prod] at dense
  have lower := (shared_square _ _ dense).trans
    (Nat.mul_le_mul_left _ (squares_le_count yes P))
  rw [mul_pow, sq (Fintype.card H)]
  simp only [Fintype.card_prod, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)

variable [Nonempty H] [Nonempty U]

/-- At every threshold no greater than the guaranteed probability, the
test accepts precisely when a coefficient witness exists. -/
theorem threshold_iff {k R n : ℕ} {L : H → C → Matrix I J ℚ} {mix : H → H → H}
    {P : S → U → Matrix J J ℚ} (cap : ∀ h, rowRank (stack (L h)) ≤ k)
    (dense : Fintype.card (S × U) ≤ R * ∑ s, (good (P s)).card)
    (small : (Fintype.card H * R) ^ 2 ≤ n) :
    Fintype.card (H × H × S × U × U) ≤ n * count k L mix P ↔ Positive k L mix := by
  constructor
  · intro many
    by_contra no
    rw [count_zero_of_not_positive cap no P, mul_zero] at many
    exact (not_lt_of_ge many) Fintype.card_pos
  · intro yes
    exact (count_lower dense yes).trans (Nat.mul_le_mul_right _ small)

end Direct.Section.Mask
