import NormalizedPair

/-! A quotient of the interval by one of the four run factors gives
an actual length-82 pair, starting with the integral lag equations. -/
open Polynomial Golay GolaySelector FromGolay ReciprocalSelector HalfDescent
open BinaryFactors ValuationCases NormalizedPair

namespace Regular164
noncomputable section
local notation "F" => ZMod 2
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

def descends : Prop := ∃ r s, Pair 82 r s

def Run (p : F[X]) : Prop :=
  ∃ v, (v=1 ∨ v=2 ∨ v=41 ∨ v=82) ∧ p*(1+X^v)=Full 164

private def code (v : ℕ) : ℕ :=
  if v=1 then 0x55555555555555555555555555555555555555555
  else if v=2 then 0x33333333333333333333333333333333333333333
  else if v=41 then 0x7fffffffffc0000000001ffffffffff
  else 0x3ffffffffffffffffffff

private def digit (v i : ℕ) : F :=
  if i<164 ∧ (code v).testBit i then 1 else 0

private def test (v : ℕ) : Prop :=
  code v ∈ SupportCompression.regular ∧
    ∀ k : Fin 246, digit v k.val + (if v≤k.val then digit v (k.val-v) else 0)
       = if k.val<164 then 1 else 0

private theorem known (v : ℕ) (ok : v=1 ∨ v=2 ∨ v=41 ∨ v=82) : test v := by
  rcases ok with rfl | rfl | rfl | rfl <;> unfold test <;> decide +kernel

private def flat (v : ℕ) := Low 164 (fun i => (code v).testBit i)

private theorem flat_coeff (v i : ℕ) : (flat v).coeff i=digit v i := mask_coeff _ _ _

private theorem interval (v : ℕ) (ok : v=1 ∨ v=2 ∨ v=41 ∨ v=82) :
    flat v*(1+X^v)=Full 164 := by
  ext i
  rw [mul_add,mul_one,coeff_add,coeff_mul_X_pow',flat_coeff]
  have c : (Full 164).coeff i=if i<164 then 1 else 0 := by
    simp [Full,Low,unitRow,mask_coeff]
  simp only [c, flat_coeff]
  by_cases h : i<246
  · exact (known v ok).2 ⟨i,h⟩
  · have le : v≤82 := by omega
    simp [digit,show ¬i<164 by omega,show ¬i-v<164 by omega]

theorem shorten {r s : Row} (h : Pair 164 r s) (reg : Run (A 164 r s)) :
    descends := by
  obtain ⟨v,hv,prod⟩ := reg
  have nz : (1+X^v : F[X])≠0 := by
    intro e
    have t := interval v hv
    rw [e,mul_zero] at t
    have d := full_degree 163
    rw [←t,natDegree_zero] at d
    contradiction
  have eq := mul_right_cancel₀ nz (prod.trans (interval v hv).symm)
  have bit (i : ℕ) (hi : i<164) : (code v).testBit i=decide (r i=s i) := by
    have c := congrArg (fun x : F[X] => x.coeff i) eq
    simp only [A,Low,mask_coeff,agree,flat,hi,true_and] at c
    by_cases d : r i=s i <;> cases a : (code v).testBit i <;> simp_all
  obtain ⟨x,y,hx,hy,hc⟩ := SupportCompression.regular164 _ (known v hv).1
    r s h.first h.second h.lags bit
  exact ⟨x,y,hx,hy,hc⟩

#print axioms shorten
end
end Regular164
