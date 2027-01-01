import Direct.RepeatCutSample

/-! A list of long rows can cover only a small fraction of the sample.
The sample is indexed, so duplicate words keep their multiplicities. -/

open Finset UniformBarrier Direct.Repetition.Pivot
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I J R : Type} [DecidableEq I] [Fintype I] [Fintype J] [Nonempty J]
  {Q : J → Input I} {e L : ℕ}

theorem sample_face (acc : Accurate Q e) (S : Finset I) (x : Input I) (len : L ≤ S.card) :
    (hits Q (face S x) : ℚ) / Fintype.card J ≤
      1 / (2 : ℚ)^L + (e : ℚ) / ((Fintype.card (Input I) : ℚ) * Fintype.card J) := by
  have a := fraction_bound Fintype.card_pos Fintype.card_pos (acc _ _ (face_cell S x)).1
  rw [mul_comm (Fintype.card J : ℚ)] at a
  refine a.trans (add_le_add ?_ le_rfl)
  have low : (face S x).card * 2^L ≤ Fintype.card (Input I) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) len)).trans
      (pinned_bound _ S x (fun _ m => (mem_filter.mp m).2))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos zero_lt_two _),one_mul]
  exact_mod_cast low

theorem sample_long (acc : Accurate Q e) (D : Finset R) (keys : R → Finset I)
    (values : R → Input I) (E : Finset (Input I)) (len : ∀ a ∈ D, L ≤ (keys a).card)
    (cover : ∀ j, Q j ∈ E → ∃ a ∈ D, Agrees (keys a) (Q j) (values a)) :
    (hits Q E : ℚ) / Fintype.card J ≤
      (D.card : ℚ) * (1 / (2 : ℚ)^L + (e : ℚ) /
        ((Fintype.card (Input I) : ℚ) * Fintype.card J)) := by
  let block := fun a => univ.filter fun j => Q j ∈ face (keys a) (values a)
  have sub : (univ.filter fun j => Q j ∈ E) ⊆ D.biUnion block := by
    intro j hj
    obtain ⟨a,ha,w⟩ := cover j (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,w⟩⟩⟩
  have bound : hits Q E ≤ ∑ a ∈ D, hits Q (face (keys a) (values a)) :=
    (card_le_card sub).trans card_biUnion_le
  have z := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℚ)).mpr bound)
    (Nat.cast_nonneg (Fintype.card J))
  rw [Nat.cast_sum,div_eq_mul_inv (∑ a ∈ D, (hits Q (face (keys a) (values a)) : ℚ)),
    sum_mul] at z
  simp only [← div_eq_mul_inv] at z
  refine z.trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha => sample_face acc _ _ (len a ha)

end Direct.Repetition.Cut
