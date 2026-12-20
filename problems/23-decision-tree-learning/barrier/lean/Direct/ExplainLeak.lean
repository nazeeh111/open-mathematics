import Direct.ExplainForce

/-! The absolute leakage estimate with an arbitrary mask. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Table

variable {I E J K : Type} [Fintype I] [Fintype E] [DecidableEq I]
  [Field K] {U : Table I E} {t : ℕ} {S : Finset I} {T : Finset J}
  {p : Finset I → Finset J → K}

/-- Errors on the witness support with the mask input fixed. -/
def bad (U : Table I E) (p : Finset I → Finset J → K) (m : Map J Bool)
    (b : Bool) (Z : Finset J) :=
  univ.filter fun X => p X Z ≠ 0 ∧ xor (U.parity X) (m Z) ≠ b

theorem Thin.slice (h : U.Thin t) (top : Top p S T) (short : S.card < t)
    (m : Map J Bool) (b : Bool) {Z} (here : raw p S Z ≠ 0) :
    (U.misses S).card * size I ≤ (U.bad p m b Z).card * 2^(2+t+S.card) := by
  let v := !(xor b (m Z))
  have wrong : xor v (m Z) ≠ b := by
    unfold v
    cases b <;> cases m Z <;> decide
  have bound : (U.fixed S v).card ≤ (U.bad p m b Z).card * 2^S.card := by
    apply refill
    intro X hx
    obtain ⟨Y,e,nz⟩ := free_of_maximal (top.at_mask here) X
    have out : U.parity Y = v := (mem_filter.mp hx).2 Y e
    exact ⟨Y,mem_filter.mpr ⟨mem_univ _,nz,by rw [out]; exact wrong⟩,e⟩
  refine (h.forced short v).trans ?_
  calc
    _ ≤ (U.bad p m b Z).card * 2^S.card * 2^t * 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [pow_add,pow_add]; ring

variable [Fintype J] [DecidableEq J]

/-- Sum of bad slices, counting each input exactly once. -/
def leakage (U : Table I E) (p : Finset I → Finset J → K)
    (m : Map J Bool) (b : Bool) : ℕ :=
  ∑ Z, (U.bad p m b Z).card

theorem Thin.leak (h : U.Thin t) (top : Top p S T)
    (short : S.card < t) (m : Map J Bool) (b : Bool) :
    (U.misses S).card * size I * size J ≤
      U.leakage p m b * 2^(2+t+S.card+T.card) := by
  let Zs := univ.filter (fun Z => raw p S Z ≠ 0)
  let w := (U.misses S).card * size I
  have pop : size J ≤ Zs.card * 2^T.card := plentiful top.nonzero
  have le : Zs.card * w ≤ U.leakage p m b * 2^(2+t+S.card) := by
    rw [leakage,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Zs))
    have a := sum_le_sum (fun Z (hz : Z ∈ Zs) =>
      h.slice top short m b (Z := Z) (mem_filter.mp hz).2)
    simpa [w] using a
  rw [pow_add (2:ℕ) (2+t+S.card), ← mul_assoc]
  refine (Nat.mul_le_mul_left w pop).trans ?_
  rw [← mul_assoc,mul_comm w]
  exact Nat.mul_le_mul_right _ le

end Table

end Direct.Explain
