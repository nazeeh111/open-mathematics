import Direct.CrownSolo

/-! The product lower bound for a dominant block holds in every exact raw tree. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {i : I} {S : Finset I} {n : ℕ}

theorem Split.small (h : Split S J Q f)
    (lo : V (Q false) + V (Q true) ≤ 1) :
    V J * (V (Q false) + V (Q true)) ≤ V f := by
  by_cases active : ∃ b, live (Q b)
  · obtain ⟨b,p⟩ := active
    obtain ⟨z,e⟩ := h.expose p
    have bound : V J ≤ V f := by rw [← e]; exact V_slice S z f
    have move := Nat.mul_le_mul_left (V J) lo
    rw [mul_one] at move
    exact move.trans bound
  push_neg at active
  obtain ⟨u,a⟩ := flat_of_dead (active false)
  obtain ⟨v,b⟩ := flat_of_dead (active true)
  simp [a,b,V_flat]

theorem Split.resolved (h : Split S J Q f) (ins : i ∈ S)
    (on : live J) (stop : ∀ a, ¬live (atBit J i a)) :
    V J * (V (Q false) + V (Q true)) ≤ V (atBit f i false) + V (atBit f i true) := by
  obtain ⟨u,p⟩ := literal_value on stop false
  obtain ⟨v,q⟩ := literal_value on stop true
  have ne : u ≠ v := by
    intro e
    subst v
    have eq : (false : Bool) = true := congrFun (p.symm.trans q) (fun _ => false)
    exact Bool.false_ne_true eq
  have a := (h.open_inner ins u).at_answer p
  have b := (h.open_inner ins v).at_answer q
  have le := Nat.mul_le_mul_right (V (Q false)+V (Q true)) (literal_V stop)
  rw [one_mul] at le
  cases u <;> cases v <;> first | exact (ne rfl).elim | (rw [a,b]; omega)

theorem lower_product (S : Finset I) (t : Ch f n) :
    ∀ J Q, Split S J Q f → V J * (V (Q false) + V (Q true)) ≤ n := by
  induction t with
  | leaf c =>
    intro J Q h
    by_cases on : live J
    · have a := h.V_answer on false
      have b := h.V_answer on true
      rw [V_flat] at a b
      have eq : V (Q false)+V (Q true) = 0 := by omega
      rw [eq,mul_zero]
    obtain ⟨d,e⟩ := flat_of_dead on
    simp [e,V_flat]
  | @ask f i l r t0 t1 left right =>
    intro J Q h
    by_cases big : 1 < V (Q false) + V (Q true)
    · apply le_trans _ (le_max_right 1 (l+r))
      by_cases ins : i ∈ S
      · by_cases p : ∃ a, live (atBit J i a)
        · have a := left _ _ (h.open_inner ins false)
          have b := right _ _ (h.open_inner ins true)
          have move := Nat.mul_le_mul_right (V (Q false)+V (Q true)) (V_live_split p)
          rw [add_mul] at move
          exact move.trans (Nat.add_le_add a b)
        push_neg at p
        by_cases on : live J
        · exact (h.resolved ins on p).trans (Nat.add_le_add (V_lower t0) (V_lower t1))
        obtain ⟨c,e⟩ := flat_of_dead on
        simp [e,V_flat]
      have a := left _ _ (h.open_side ins false)
      have b := right _ _ (h.open_side ins true)
      have mv := Nat.add_le_add (step_side h.first big false i) (step_side h.first big true i)
      rw [add_add_add_comm] at mv
      have scale := Nat.mul_le_mul_left (V J) mv
      rw [mul_add _ (_ + _) (_ + _)] at scale
      exact scale.trans (Nat.add_le_add a b)
    exact (h.small (le_of_not_gt big)).trans (V_lower (.ask i t0 t1))

theorem dominant_product (h : Split S J Q f) : V J * (V (Q false)+V (Q true)) ≤ V f :=
  lower_product S (V_realized _) _ _ h

end Direct.Crown
