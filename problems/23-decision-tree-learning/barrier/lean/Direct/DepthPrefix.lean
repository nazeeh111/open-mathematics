import Direct.DepthResidual

/-! Each coordinate of the exceptional set has three possibilities.
Pay for a pin only when it is actually used. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

variable {I J : Type} [DecidableEq I] {B S E : Finset I} {f : Fn I}
    {k : ℕ} {q : ℝ} {A : Finset J} {P : J → Finset I} {x : J → Input I}
    {z : Input I} {i : I} {b : Bool}

def decidePin (P : J → Finset I) (x : J → Input I) (i : I) (v : Option Bool) (j : J) :=
  (if i ∈ P j then some (x j i) else none) = v

theorem split_three (A : Finset J) (P : J → Finset I) (x : J → Input I) (i : I) (q : ℝ) :
    total q A P =
      total q (portion A (decidePin P x i none)) P +
      total q (portion A (decidePin P x i (some false))) P +
      total q (portion A (decidePin P x i (some true))) P := by
  simp only [total,portion,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases t : i ∈ P j <;> cases e : x j i <;> simp [decidePin,t,e]

theorem take_bit (v : Bool) (inc : Includes A P x S z) :
    Includes (portion A (decidePin P x i (some v))) P x
      (insert i S) (Function.update z i v) := by
  refine extend_pins inc v _ ?_
  intro j _ h
  by_cases mem : i ∈ P j
  · simpa [mem,decidePin] using h
  simp [decidePin,mem] at h

theorem omit_bit (rem : Remaining A P B S (insert i E)) :
    Remaining (portion A (decidePin P x i none)) P B S E := by
  intro j hj l hl mem
  obtain ⟨inA,blank⟩ := in_portion.mp hj
  have out : i ∉ P j := by intro t; simp [decidePin,t] at blank
  exact (rem _ inA _ hl mem).imp_right fun h =>
    (mem_insert.mp h).resolve_left (show l ≠ i by rintro rfl; contradiction)

theorem fix_bit (rem : Remaining A P B S (insert i E)) (v : Bool) :
    Remaining (portion A (decidePin P x i (some v))) P B (insert i S) E := by
  intro j hj l hl mem
  rcases rem j (in_portion.mp hj).1 l hl mem with p|p
  · exact Or.inl (mem_insert_of_mem p)
  exact (mem_insert.mp p).imp_left (fun eq => mem_insert.mpr (Or.inl eq))

variable [Fintype I]

theorem prefix_estimate (pos : 0 < q) (cap : (k:ℝ) ≤ q) (short : Short f B k b)
    (v : Valid A P x f) (inc : Includes A P x S z)
    (rem : Remaining A P B S E) (label : ∀ j ∈ A, f (x j) = b)
    (fresh : Disjoint E S) :
    total q A P ≤ weightP q S * (1+2/q)^E.card := by
  induction E using Finset.induction_on generalizing A S z with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact residual pos cap short v inc rem label (Nat.le_add_right _ _)
  | @insert i E out ih =>
    obtain ⟨is,dis⟩ := disjoint_insert_left.mp fresh
    have fix : ∀ a, total q (portion A (decidePin P x i (some a))) P ≤
        weightP q (insert i S)*(1+2/q)^E.card := by
      intro a
      exact ih (v.sub (portion_sub A _)) (take_bit a inc) (fix_bit rem a)
        (fun j h => label j (in_portion.mp h).1) (disjoint_insert_right.mpr ⟨out,dis⟩)
    have incOmit : Includes (portion A (decidePin P x i none)) P x S z :=
      fun j h => inc j (in_portion.mp h).1
    have skip := ih (v.sub (portion_sub A _)) incOmit (omit_bit rem)
      (fun j h => label j (in_portion.mp h).1) dis
    rw [split_three A P x i q,card_insert_of_not_mem out]
    refine le_trans (add_le_add (add_le_add skip (fix false)) (fix true)) (le_of_eq ?_)
    rw [weightP,weightP,card_insert_of_not_mem is,pow_succ _ S.card,pow_succ _ E.card]
    ring

theorem sign (pos : 0 < q) (cap : (k:ℝ) ≤ q) (short : Short f B k b)
    (v : Valid A P x f) (label : ∀ j ∈ A, f (x j) = b) :
    total q A P ≤ (1+2/q)^B.card := by
  have start : Includes A P x ∅ (fun _ => false) := by simp [Includes,Agrees]
  have t := prefix_estimate pos cap short v start
    (E := B) (fun _ _ _ _ g => Or.inr g) label (by simp)
  simpa [weightP] using t

theorem combined (pos : 0 < q) (cap : (k:ℝ) ≤ q)
    (short : ∀ b, Short f B k b) (v : Valid A P x f) :
    total q A P ≤ 2*(1+2/q)^B.card := by
  let test := fun b j => f (x j) = b
  have hit : ∀ j ∈ A, ∃ b ∈ univ, test b j := fun j _ => ⟨f (x j),mem_univ _,rfl⟩
  refine le_trans (union_total (P := P) pos _ _ hit) ?_
  have t := sum_le_sum (s := (univ : Finset Bool)) (fun b _ =>
    sign pos cap (short b) (v.sub (portion_sub A (test b))) (fun _ h => (in_portion.mp h).2))
  simpa only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] using t

end Direct.Primes.Depth
