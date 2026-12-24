import Direct.TollSelections
import Direct.TollCeiling
import Direct.CrownGap

/-! Only a highest-fee slot could exhaust the allowance and it must have a subcube enabling set. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
    {S : J → Finset I} {g : J → Fb I} {A : Finset J} {P : Finset I}
    {f : Fb I} {c : ℕ} {j p : J} {u : J → ℕ}

theorem selections.pair (d : Independent S g) (h : selections P f A g)
    (chosen : j ∈ A) (retained : p ∈ A) (different : p ≠ j) :
    V (g j) + V (g p) ≤ V f := by
  have b : V (g p) ≤ ∑ i ∈ A.erase j, V (g i) :=
    single_le_sum (f := fun i => V (g i)) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨different,retained⟩)
  have full := h.bound d
  rw [← add_sum_erase A (fun i => V (g i)) chosen] at full
  exact (Nat.add_le_add_left b _).trans full

theorem selections.spare (d : Independent S g) (h : selections P f A g)
    (bound : Ceiling f c) (big : 2 ≤ V f)
    (liveA : ∀ i ∈ A, live (g i)) (fees : ∀ i ∈ A, good (g i) (u i))
    (chosen : j ∈ A) (retained : p ∈ A) (different : p ≠ j)
    (maximal : u p ≤ u j) : u p < c := by
  have sum := h.pair d chosen retained different
  by_cases low : 2*V (g p) ≤ V f
  · exact bound.increment big (fees p retained)
      (bank_half (V_positive (liveA p retained)) low)
  have small : 2*V (g j) ≤ V f := by omega
  exact lt_of_le_of_lt maximal (bound.increment big (fees j chosen)
    (bank_half (V_positive (liveA j chosen)) small))

omit [DecidableEq J] in
theorem selections.own (h : selections P f A g) (big : 2 ≤ V f) (ok : j ∈ A)
    (price : good (g j) (u j)) : paid f (u j) := by
  obtain ⟨z,e⟩ := h j ok
  rcases price with ⟨_,s⟩|⟨_,s⟩|⟨_,t⟩
  · exact (paid_two big).weaker (by omega)
  · exact (paid_two big).weaker (by omega)
  rw [← e] at t
  exact le_trans t (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (V_slice P z f) _) (U_slice false P z f))
    (U_slice true P z f))

theorem selections.protect (d : Independent S g) (h : selections P f A g)
    (bound : Ceiling f c) (big : 2 ≤ V f)
    (liveA : ∀ i ∈ A, live (g i)) (fees : ∀ i ∈ A, good (g i) (u i))
    (chosen : j ∈ A) (retained : p ∈ A) (maximal : u p ≤ u j)
    (condition : p = j → ∃ b z, Span (S j) (g j) f b z) :
    u p < c := by
  by_cases eq : p = j
  · subst p
    obtain ⟨b,z,w⟩ := condition rfl
    exact bound.increment big (fees j chosen) (w.gain (liveA j chosen))
  exact h.spare d bound big liveA fees chosen retained eq maximal

end Direct.Toll
