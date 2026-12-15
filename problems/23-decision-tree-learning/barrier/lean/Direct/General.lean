import Direct.Length
import Direct.Uniform

/-!
End-to-end finite search from general CNF via the adaptive theorem.
The integer comparison is conditional only on the displayed polynomial
budget. No computational hardness assertion is a formal premise.
-/

open UniformBarrier
open scoped Classical
namespace Direct
open Numeric Chain

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 2200000

/-- For every fixed exponent of permitted learner outputs and every
fixed power used in the polynomial simulation bound, the same finite
reduction works for every sufficiently large length counted in literals.
The dimension and code are fixed before the formula or learner. -/
theorem uniform_cnf (r d : ℕ) :
    ∃ L₀, ∀ L ≥ L₀,
      ∃ (s : Parameters) (v b a : ℕ) (E : s.Vectors (2*L+1)),
        Scale (2*L+1) r s v b a ∧
        (∀ x y i, E (x+y) i = E x i + E y i) ∧ Parameters.Correctable E ∧
        Nat.log 2 s.n * Nat.log 2 L ≤ (timeFactor * 3)*L ∧
        Below L s.n d ∧
        ∀ F : Formula L, Nonempty (Numbering F) ∧
          ∀ e : Numbering F, Solves E F e (leafExponent r s.n) v b := by
  obtain ⟨m₀,h⟩ := uniform_interactive r
  let t := 8*((timeFactor * 3+1)*d)^4 + 5
  refine ⟨max m₀ (2^t),?_⟩
  intro L large
  obtain ⟨long,enough⟩ := max_le_iff.mp large
  have pos : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le enough
  have lg : t ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) enough
  obtain ⟨s,v,b,a,E,scale,linear,repair,works⟩ := h (2*L+1) (by omega)
  have clock := scale_length scale pos
  have cost : Below L s.n d :=
    price pos scale.dimension clock
      ((Nat.le_add_left 5 _).trans lg)
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 5)) lg)
  exact ⟨s,v,b,a,E,scale,linear,repair,clock,cost,
    fun F => ⟨numbering F, fun e => transfer F e (works _ (few L) (compiled F e))⟩⟩

end Direct
