import Direct.CrownDirection

/-! The first directional cost inequality under arbitrary interleaving. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {S : Finset I} {n : ℕ}

theorem direction_V (S : Finset I) (t : Ch f n) (b : Bool) :
    ∀ J Q, Split S J Q f → 2 ≤ U b J → live (Q b) → U b (Q b) ≤ n := by
  induction t with
  | leaf c =>
    intro J Q h two side
    exact (dead_flat c (h.live_answer (active_of_two two) side)).elim
  | @ask f i l r t0 t1 left right =>
    intro J Q h two side
    apply le_trans _ (le_max_right 1 (l+r))
    by_cases inside : i ∈ S
    · by_cases some : ∃ a, 2 ≤ U b (atBit J i a)
      · obtain ⟨a,p⟩ := some
        cases a
        · exact le_trans (left _ _ (h.open_inner inside false) p side) (Nat.le_add_right _ _)
        exact le_trans (right _ _ (h.open_inner inside true) p side) (Nat.le_add_left _ _)
      have drop (a : Bool) : V (Q b) ≤ V (atBit f i a) :=
        (h.open_inner inside a).available (both_one two some a)
      have u := (drop false).trans (V_lower t0)
      have v := (drop true).trans (V_lower t1)
      have p := U_cap b side
      omega
    have first : U b (atBit (Q b) i false) ≤ l := by
      by_cases p : live (atBit (Q b) i false)
      · exact left _ _ (h.open_side inside false) two p
      exact (h.side_cost inside (active_of_two two) side _ p).trans (V_lower t0)
    have second : U b (atBit (Q b) i true) ≤ r := by
      by_cases p : live (atBit (Q b) i true)
      · exact right _ _ (h.open_side inside true) two p
      exact (h.side_cost inside (active_of_two two) side _ p).trans (V_lower t1)
    exact (U_step _ _ _).trans (Nat.add_le_add first second)

theorem dominant_transfer (h : Split S J Q f) (two : 2 ≤ U b J)
    (side : live (Q b)) : U b (Q b) ≤ V f :=
  direction_V S (V_realized _) b J Q h two side

end Direct.Crown
