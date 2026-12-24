import Direct.TollWire
import Direct.TollSpend

/-! The total initial weight is controlled by the hidden raw tree through the directional products. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {A : Finset J} {a : J → ℕ} {k : ℕ}

theorem fee_le {v : ℕ} (ok : good f v) (bound : 2 ≤ U false f) :
    (2:ℕ) ^ max 1 v ≤ U false f ^ 9 := by
  by_cases low : v ≤ 1
  · rw [max_eq_left low,pow_one]
    exact bound.trans (Nat.le_self_pow (by decide) _)
  rcases ok with ⟨_,e⟩|⟨_,e⟩|⟨p,u⟩
  · omega
  · omega
  rw [max_eq_right (by omega)]
  have cut : 2^v * 64 ≤ 4 * V f ^ 9 := by
    have h : 2^(v+6) ≤ 4 * V f ^ 9 := le_trans u (maximum_bank f (by omega))
    rw [pow_add] at h
    exact h
  apply le_trans _ (Nat.pow_le_pow_left (V_le_U false f) _)
  omega

theorem Independent.term_weight (d : Independent S g) (on : ∀ i, live (g i))
    (law : ∀ x, f x = q (fun j => g j x)) (up : increasing q) (e : negative q A)
    (fees : ∀ j, 2^(a j) ≤ U false (g j) ^ 9) :
    weight a A ≤ U false f ^ 9 := by
  unfold weight
  rw [← prod_pow_eq_pow_sum]
  have p : (∏ j ∈ A, 2^(a j)) ≤ ∏ j ∈ A, U false (g j)^9 :=
    by
      clear e
      induction A using Finset.induction_on with
      | empty => simp
      | @insert i A no ih =>
        rw [prod_insert no,prod_insert no]
        exact Nat.mul_le_mul (fees i) ih
  rw [prod_pow] at p
  exact p.trans (Nat.pow_le_pow_left (d.charge on up e law) _)

theorem Independent.initial (d : Independent S g) (on : ∀ i, live (g i))
    (inc : ∀ j, increasing (g j)) (law : ∀ x, f x = q (fun j => g j x))
    (up : increasing q) (liveQ : live q) (w : short q k)
    (fees : ∀ j, 2^(a j) ≤ U false (g j) ^ 9) :
    total q ∅ a ≤ k * V f * (2*V f)^9 := by
  have v := d.logical on inc law
  have l := V_positive liveQ
  have cap := U_cap false (positive_live (show 0 < V f by omega))
  have count : (pools q ∅).card ≤ k * V f :=
    (card_le_card (filter_subset _ (zeros q))).trans
      ((w.bound liveQ).trans (Nat.mul_le_mul_left k v))
  have point : ∀ N ∈ pools q ∅, weight a N ≤ (2*V f)^9 := by
    intro N h
    have p := mem_zeros.mp (mem_filter.mp h).1
    exact (d.term_weight on law up p fees).trans (Nat.pow_le_pow_left cap _)
  have m := sum_le_card_nsmul _ _ _ point
  exact le_trans m (Nat.mul_le_mul_right _ count)

end Direct.Toll
