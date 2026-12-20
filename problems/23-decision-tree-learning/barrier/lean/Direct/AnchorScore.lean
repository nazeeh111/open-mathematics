import Direct.AnchorTail

/-! An exponential moment for large monomials with few unflipped positions. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I : Type} [DecidableEq I] [Fintype I]

def score (v : Bool) (b : Bool × Bool) : ℚ :=
  if b.1 then 5 / 4 else if b.2 = v then 1 else 1 / 2

def worth (p : Pattern I) (w : sample I) : ℚ :=
  ∏ i ∈ p.1, score (p.2 i) (w.1 i, w.2 i)

theorem fair (p : Pattern I) :
    ∑ w : sample I, worth p w = (trials I : ℚ)^2 := by
  let f := fun (i : I) (u : Bool × Bool) =>
    if i ∈ p.1 then score (p.2 i) u else (1:ℚ)
  have each (i : I) : ∑ b, f i b = (4:ℚ) := by
    rw [Fintype.sum_prod_type]
    by_cases hi : i ∈ p.1 <;> cases e : p.2 i <;>
      norm_num [Fintype.sum_bool,f,score,hi,e]
  let eqv : (I → Bool × Bool) ≃ sample I :=
    Equiv.arrowProdEquivProdArrow _ (fun _ => Bool) (fun _ => Bool)
  calc
    _ = ∑ y : I → Bool × Bool, ∏ i, f i (y i) := by
      symm
      apply Fintype.sum_equiv eqv
      intro y
      change (∏ i, if i ∈ p.1 then score (p.2 i) (y i) else 1) =
        ∏ i ∈ p.1, score (p.2 i) (y i)
      rw [← prod_filter]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [each,prod_const,card_univ,trials,Input,Fintype.card_fun,
        Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [← pow_mul,mul_comm,pow_mul]
      norm_num

def badZeros (p : Pattern I) (w : sample I) :=
  p.1.filter (fun i => w.1 i = false ∧ w.2 i ≠ p.2 i)

omit [Fintype I] [DecidableEq I] in
theorem cost (p : Pattern I) (w : sample I) :
    worth p w = (5/4 : ℚ)^(marks p.1 (ones I) w.1).card *
      (1/2 : ℚ)^(badZeros p w).card := by
  unfold worth marks badZeros
  rw [← prod_const,← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  cases e : w.1 i <;> by_cases m : w.2 i = p.2 i <;> simp [score,e,m,ones]

def trouble (p : Pattern I) (d : ℕ) (w : sample I) : Prop :=
  5*d ≤ (marks p.1 (ones I) w.1).card ∧ (badZeros p w).card ≤ d

omit [Fintype I] [DecidableEq I] in
theorem cheap (p : Pattern I) (w : sample I) : 0 ≤ worth p w := by
  rw [cost]
  positivity

omit [Fintype I] [DecidableEq I] in
theorem trouble_cost {p : Pattern I} {d : ℕ} {w : sample I} (h : trouble p d w) :
    1 ≤ (2/3 : ℚ)^d * worth p w := by
  rw [cost]
  calc
    _ ≤ (2/3 : ℚ)^d * ((5/4)^(5*d) * (1/2)^d) := by
      rw [pow_mul,← mul_pow,← mul_pow]
      exact one_le_pow₀ (by norm_num)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h.1)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.2)
        (by positivity) (by positivity)

theorem trouble_mass (p : Pattern I) (d : ℕ) :
    ratMass (trouble p d) ≤ (2/3 : ℚ)^d := by
  have pos : 0 < trials I := Fintype.card_pos
  unfold ratMass pairSet
  rw [div_le_iff₀ (by positivity),← fair p,mul_sum,← sum_boole]
  apply sum_le_sum
  intro w _
  split
  · exact trouble_cost (by assumption)
  exact mul_nonneg (by positivity) (cheap _ _)

end Direct.Anchor
