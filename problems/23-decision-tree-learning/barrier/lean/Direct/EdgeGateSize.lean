import Direct.TollPrivate
import Direct.TollFirst
import Direct.TollOuter

/-! Two size estimates needed by the polynomial search. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.GraphGate
set_option maxHeartbeats 360000

open Direct.Toll
set_option exponentiation.threshold 1024

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {A Y : Finset J} {a : J → ℕ} {r k : ℕ}

/-- This is the bound used to enumerate the possible activation sets.
It counts arbitrary arities, including all high-degree stars. -/
theorem list_size (frame : Frame S g q f r) (p : live f)
    (n : negative q A) (Ysub : Y ⊆ A) (price : ∀ i ∈ Y, 2 ≤ U false (g i)) :
    Y.powerset.card ≤ 2*V f := by
  have v := frame.blocks.charge frame.on frame.up n frame.law
  have low : ∀ j ∈ A \ Y, 1 ≤ U false (g j) :=
    fun i _ => (V_positive (frame.on i)).trans (V_le_U ..)
  have plus := prod_le_prod (fun _ _ => Nat.zero_le 1) low
  simp only [prod_const_one] at plus
  rw [card_powerset]
  refine le_trans ?_ (v.trans (U_cap false p))
  rw [← prod_sdiff Ysub]
  have lo := prod_le_prod (fun _ _ => Nat.zero_le 2) price
  rw [prod_const] at lo
  simpa only [one_mul] using Nat.mul_le_mul plus lo

theorem cover_fee (frame : Frame S g q f r) (p : live f)
    (n : negative q A) (fee : ∀ j ∈ A, 2^(a j) ≤ U false (g j)^512)
    (le : 2*V f ≤ 2^k) : (∑ j ∈ A, a j) ≤ 512*k := by
  have u := ((frame.blocks.charge frame.on frame.up n frame.law).trans
    (U_cap false p)).trans le
  have pay := prod_le_prod (fun j _ => Nat.zero_le (2^(a j))) fee
  rw [prod_pow_eq_pow_sum,prod_pow] at pay
  have bound := pay.trans (Nat.pow_le_pow_left u 512)
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at bound
  omega

end Direct.GraphGate
