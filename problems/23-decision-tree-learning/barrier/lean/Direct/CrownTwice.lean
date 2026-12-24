import Direct.CrownRaise

/-! The second directional cost inequality, including a final literal in a live side. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {i : I} {S : Finset I} {n : ℕ}

theorem Split.literal_side (h : Split S J Q f) (out : i ∉ S)
    (side : live (Q b)) (d : ∀ a, ¬live (atBit (Q b) i a)) :
    ∃ a, atBit f i a = J := by
  obtain ⟨a,eq⟩ := literal_value side d b
  obtain ⟨_,p⟩ := literal_value side d (!b)
  have e := h.first.alternate p
  have all (c : Bool) : atBit (Q c) i a = flat c := by
    by_cases ne : c = b
    · exact ne.symm ▸ eq
    have cb : c = !b := by cases c <;> cases b <;> simp at *
    rw [cb,e]
    rfl
  refine ⟨a,?_⟩
  funext x
  exact ((h.open_side out a).run x).trans (congrFun (all (J x)) x)

theorem direction_U (S : Finset I) (t : Mark b f n) :
    ∀ J Q, Split S J Q f → 2 ≤ U b J → live (Q b) → 2 * V (Q b) ≤ n := by
  induction t with
  | leaf c =>
    intro J Q h two side
    exact (dead_flat c (h.live_answer (active_of_two two) side)).elim
  | stop f _ =>
    intro J Q h two _
    exact Nat.mul_le_mul_left _ (h.V_answer (active_of_two two) b)
  | @ask f i l r t0 t1 left right =>
    intro J Q h two side
    by_cases inside : i ∈ S
    · by_cases some : ∃ a, 2 ≤ U b (atBit J i a)
      · obtain ⟨a,p⟩ := some
        cases a
        · exact le_trans (left _ _ (h.open_inner inside false) p side) (Nat.le_add_right _ _)
        exact le_trans (right _ _ (h.open_inner inside true) p side) (Nat.le_add_left _ _)
      have drop (a : Bool) : V (Q b) ≤ V (atBit f i a) :=
        (h.open_inner inside a).available (both_one two some a)
      have u := (drop false).trans (V_to_mark t0)
      have v := (drop true).trans (V_to_mark t1)
      omega
    by_cases some : ∃ a, live (atBit (Q b) i a)
    · have first : 2 * V (atBit (Q b) i false) ≤ l := by
        by_cases p : live (atBit (Q b) i false)
        · exact left _ _ (h.open_side inside false) two p
        obtain ⟨v,eq⟩ := flat_of_dead p
        rw [eq,V_flat]
        omega
      have second : 2 * V (atBit (Q b) i true) ≤ r := by
        by_cases p : live (atBit (Q b) i true)
        · exact right _ _ (h.open_side inside true) two p
        obtain ⟨v,eq⟩ := flat_of_dead p
        rw [eq,V_flat]
        omega
      have := V_live_split some
      omega
    push_neg at some
    obtain ⟨a,e⟩ := h.literal_side inside side some
    have c := literal_V some
    have u := U_lower t0
    have v := U_lower t1
    cases a
    · rw [e] at u
      omega
    rw [e] at v
    omega

theorem dominant_double (h : Split S J Q f) (two : 2 ≤ U b J)
    (side : live (Q b)) : 2 * V (Q b) ≤ U b f :=
  direction_U S (U_realized _ _) J Q h two side

end Direct.Crown
