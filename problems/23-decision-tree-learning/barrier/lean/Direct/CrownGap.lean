import Direct.CrownCopies
import Direct.CrownGain

/-! Both directional inequalities with no order hypothesis on the enclosing gate. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {S : Finset I}
    {f J : Fb I} {z : Input I} {b : Bool} {n : ℕ}

theorem span_V (S : Finset I) (t : Ch f n) (b : Bool) (z : Input I) :
    ∀ J, Span S J f b z → live J → U b J ≤ n := by
  induction t with
  | leaf c =>
    intro J h p
    have v := h.V_le
    rw [V_flat] at v
    have := V_positive p
    omega
  | @ask f i l r t0 t1 left right =>
    intro J h p
    apply le_trans _ (le_max_right 1 (l+r))
    by_cases ins : i ∈ S
    · have a : U b (atBit J i false) ≤ l := by
        by_cases d : live (atBit J i false)
        · exact left _ (h.inside ins false) d
        exact ((h.inside ins false).dead_inner d).trans (V_lower t0)
      have q : U b (atBit J i true) ≤ r := by
        by_cases d : live (atBit J i true)
        · exact right _ (h.inside ins true) d
        exact ((h.inside ins true).dead_inner d).trans (V_lower t1)
      exact (U_step b J i).trans (Nat.add_le_add a q)
    by_cases d : copies f J S i (!(z i))
    · have a := (h.V_two ins d false).trans (V_lower t0)
      have q := (h.V_two ins d true).trans (V_lower t1)
      have := U_cap b p
      omega
    have pass := h.outside ins d
    cases e : z i <;> rw [e] at pass
    · exact le_trans (left _ pass p) (Nat.le_add_right _ _)
    exact le_trans (right _ pass p) (Nat.le_add_left _ _)

theorem span_U (S : Finset I) (t : Mark b f n) (z : Input I) :
    ∀ J, Span S J f b z → live J → 2 * V J ≤ n := by
  induction t with
  | leaf c =>
    intro J h p
    have v := h.V_le
    rw [V_flat] at v
    have := V_positive p
    omega
  | stop =>
    intro J h _
    exact Nat.mul_le_mul_left _ h.V_le
  | @ask f i l r t0 t1 left right =>
    intro J h p
    by_cases ins : i ∈ S
    · by_cases d : ∃ a, live (atBit J i a)
      · have a : 2 * V (atBit J i false) ≤ l := by
          by_cases q : live (atBit J i false)
          · exact left _ (h.inside ins false) q
          obtain ⟨u,e⟩ := flat_of_dead q
          rw [e,V_flat]
          omega
        have c : 2 * V (atBit J i true) ≤ r := by
          by_cases q : live (atBit J i true)
          · exact right _ (h.inside ins true) q
          obtain ⟨u,e⟩ := flat_of_dead q
          rw [e,V_flat]
          omega
        have := V_live_split d
        omega
      push_neg at d
      obtain ⟨u,e⟩ := literal_value p d b
      have y := ((h.inside ins u).flat_b e).2
      have a := literal_V d
      have k := U_lower t0
      have c := U_lower t1
      cases u <;> omega
    by_cases d : copies f J S i (!(z i))
    · have a := (h.V_two ins d false).trans (V_to_mark t0)
      have q := (h.V_two ins d true).trans (V_to_mark t1)
      omega
    have pass := h.outside ins d
    cases e : z i <;> rw [e] at pass
    · exact le_trans (left _ pass p) (Nat.le_add_right _ _)
    exact le_trans (right _ pass p) (Nat.le_add_left _ _)

theorem Span.gain (h : Span S J f b z) (p : live J) : 2 * bank J ≤ bank f :=
  bank_double h.V_le (span_V S (V_realized _) _ z J h p)
    (span_U S (U_realized _ _) z J h p) (h.U_le _)

end Direct.Crown
