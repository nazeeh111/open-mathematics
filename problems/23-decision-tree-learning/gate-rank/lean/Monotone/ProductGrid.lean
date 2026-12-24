import Monotone.Grid
import Mathlib.Data.Nat.Log

/-! Exact product bound on the interior coordinates at a missing row.
The proof uses integer weights on tensor powers to avoid real logarithms. -/

namespace CubeTree.Grid
open Finset

private lemma expand (a t : ℕ) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (a+n)*a^n * (a+1) := by
        rw [pow_succ]
        have e : (a+(n+1))*(a^n*a) + n*a^n = (a+n)*a^n * (a+1) := by ring
        exact (Nat.le_add_right _ _).trans (le_of_eq e)
      _ ≤ a*(a+1)^n * (a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

theorem compare (a b c : ℕ) (positive : 0 < a)
    (h : ∀ t : ℕ, b^t ≤ c * a^t) : b ≤ a := by
  by_contra! e
  let t := c*a
  have wrong : (a+t)*a^t ≤ t*a^t := by
    calc
      _ ≤ a * (a+1)^t := expand _ _
      _ ≤ a * b^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
      _ ≤ a * (c * a^t) := Nat.mul_le_mul_left _ (h t)
      _ = t * a^t := by dsimp [t]; ring
  have := Nat.le_of_mul_le_mul_right wrong (Nat.pow_pos positive)
  omega

variable {I : Type} {m : I → ℕ}

def weight (m : I → ℕ) (t : ℕ) (i : I) := Nat.log 2 (m i ^ t)

lemma lower (mpos : ∀ i, 0 < m i) (t : ℕ) (S : Finset I) :
    2 ^ (∑ i ∈ S, weight m t i) ≤ (∏ i ∈ S, m i) ^ t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [sum_insert h, pow_add, prod_insert h, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (Nat.pow_pos (mpos a)).ne') ih

lemma upper (m : I → ℕ) (t : ℕ) (S : Finset I) :
    (∏ i ∈ S, m i) ^ t ≤ 2 ^ (∑ i ∈ S, weight m t i) * 2^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [sum_insert h, pow_add, prod_insert h, mul_pow, card_insert_of_not_mem h, pow_succ]
    have ub : m a ^ t ≤ 2 ^ (weight m t a) * 2 := by
      rw [← pow_succ]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    exact (Nat.mul_le_mul ub ih).trans (le_of_eq (by ring))

lemma logBound {A B : ℕ} (h : 2^A ≤ B) : A ≤ Nat.log 2 B := by
  by_contra! e
  have low : 2^(Nat.log 2 B + 1) ≤ 2^A := Nat.pow_le_pow_right (by decide) e
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  omega

variable [DecidableEq I] [Fintype I] {P N : Set (I → ℕ)}

/-- Coverage can be tested by looking at count rows with at most M s²
possible settings on the specified interior coordinates. Input hypotheses
on both families bound the product of the sizes of their interior groups. -/
theorem missing (has : ∃ x, Hole m P N x) (apart : ∀ p ∈ P, ∀ q ∈ N, ¬ p ≤ q)
    (M s : ℕ) (mp : 0 < M) (sp : 0 < s) (mpos : ∀ i, 0 < m i)
    (small : ∀ i, m i ≤ M)
    (left : ∀ p ∈ P, ∏ i ∈ interior m p, m i ≤ s)
    (right : ∀ q ∈ N, ∏ j ∈ interior m q, m j ≤ s) :
    ∃ x, Hole m P N x ∧ ∏ i ∈ interior m x, m i ≤ M*s^2 := by
  obtain ⟨x,hx,least⟩ := minimum has
  refine ⟨x,hx,compare _ _ (2 ^ (interior m x).card)
    (Nat.mul_pos mp (Nat.pow_pos sp)) ?_⟩
  intro t
  have limit : ∀ S : Finset I, (∏ i ∈ S, m i) ≤ s →
      ∑ i ∈ S, weight m t i ≤ Nat.log 2 (s^t) :=
    fun S h => logBound ((lower mpos t S).trans (Nat.pow_le_pow_left h t))
  have point (i : I) : weight m t i ≤ Nat.log 2 (M^t) := by
    apply logBound
    exact (Nat.pow_log_le_self _ (Nat.pow_pos (mpos i)).ne').trans
      (Nat.pow_le_pow_left (small i) t)
  have add := charge hx least apart (weight m t) _ _ point
    (fun p hp => limit _ (left p hp)) (fun q hq => limit _ (right q hq))
  rw [Nat.mul_comm (2 ^ (interior m x).card)]
  refine (upper m t (interior m x)).trans (Nat.mul_le_mul_right _ ?_)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) add).trans ?_
  rw [pow_add, two_mul, pow_add, mul_pow, pow_right_comm s 2 t, pow_two]
  have h := Nat.pow_log_le_self 2 (Nat.pow_pos sp : 0 < s^t).ne'
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (Nat.pow_pos mp).ne') (Nat.mul_le_mul h h)

end CubeTree.Grid
