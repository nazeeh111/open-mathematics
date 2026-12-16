import Direct.Counting

/-! Exact dyadic estimates for dense sets of fair bits. The exponent in
the moment estimate is cleared by taking eighth powers. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows

variable {I : Type} [DecidableEq I]

def holes (x : Input I) (S : Finset I) := S.filter fun i => x i = false

omit [DecidableEq I] in
theorem holes_sub {x : Input I} {S T : Finset I} (h : S ⊆ T) :
    holes x S ⊆ holes x T := filter_subset_filter _ h

theorem holes_agree {x y : Input I} {S : Finset I} (h : Agrees S x y) :
    holes x S = holes y S := by
  ext i
  by_cases hi : i ∈ S
  · simp [holes,hi,h i hi]
  simp [holes,hi]

theorem holes_union (x : Input I) (S T : Finset I) :
    holes x (S ∪ T) = holes x S ∪ holes x T := filter_union _ S T

theorem holes_many {J : Type} (x : Input I) (K : Finset J) (S : J → Finset I) :
    holes x (K.biUnion S) = K.biUnion fun j => holes x (S j) := by
  ext i
  simp only [holes,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨j,hj,hi⟩,v⟩
    exact ⟨j,hj,hi,v⟩
  rintro ⟨j,hj,hi,v⟩
  exact ⟨⟨j,hj,hi⟩,v⟩

theorem power17 (s b d : ℕ) (le : 8*d + 32*b ≤ 7*s) :
    2^d * 17^s ≤ 2^s * 2^(4*(s-b)) := by
  have one : (17:ℕ)^8 ≤ 2^33 := by decide
  have cmp : (2^d * 17^s)^8 ≤ (2^s * 2^(4*(s-b)))^8 := by
    rw [mul_pow,← pow_mul,← pow_mul (17:ℕ),Nat.mul_comm s 8,pow_mul (17:ℕ)]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one s)).trans ?_
    rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! gt
  exact (not_lt_of_ge cmp) (Nat.pow_lt_pow_left gt (by decide))

variable [Fintype I]
theorem product_on (S : Finset I) (a : ℕ) :
    (∏ i, if i ∈ S then a else 1) = a^S.card := by
  rw [← prod_filter]
  simp

theorem dense (E : Finset (Input I)) (S : Finset I) {b d : ℕ}
    (le : 8*d + 32*b ≤ 7*S.card) (few : ∀ x ∈ E, (holes x S).card ≤ b) :
    2^d * E.card ≤ Fintype.card (Input I) := by
  let w := fun (i : I) (v : Bool) => if i ∈ S ∧ v = true then (16:ℕ) else 1
  let D := 2^(4*(S.card-b))
  have lower : ∀ x ∈ E, D ≤ ∏ i, w i (x i) := by
    intro x hx
    let R := S.filter fun i => x i = true
    have n : R.card + (holes x S).card = S.card := by
      simpa [R,holes] using filter_card_add_filter_neg_card_eq_card
        (s := S) (fun i => x i = true)
    have eq : ∏ i, w i (x i) = 16^R.card := by
      rw [← product_on R 16]
      apply prod_congr rfl
      intro i _
      simp [w,R]
    rw [eq]
    show 2^(4*(S.card-b)) ≤ (2^4)^R.card
    rw [pow_mul]
    have := few x hx
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have norm : 2^S.card * (∏ i, ∑ v, w i v) = 17^S.card * Fintype.card (Input I) := by
    have cube : Fintype.card (Input I) = ∏ _i : I, (2:ℕ) := by simp [Input,Fintype.card_fun]
    rw [← product_on S 2,← product_on S 17,cube,←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [w,h,Fintype.sum_bool]
  have mom := (Nat.mul_le_mul_left (2^S.card) (Count.moment w E lower)).trans_eq norm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 17^S.card by positivity)
  calc
    17^S.card * (2^d * E.card) = 2^d * 17^S.card * E.card := by ac_rfl
    _ ≤ 2^S.card * D * E.card := Nat.mul_le_mul_right _ (power17 _ _ _ le)
    _ ≤ _ := by rw [mul_assoc]; exact mom

end Direct.Windows
