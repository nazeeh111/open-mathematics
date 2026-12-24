import Direct.CrownMeasure

/-! Both measures decrease when exposing a restriction on any number of bits. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I} {k : ℕ} {b : Bool}

theorem mark_pin (i : I) (a : Bool) (t : Mark b f k) :
    U b (atBit f i a) ≤ k := by
  induction t with
  | leaf c => exact U_lower (Mark.leaf c)
  | stop f liveF =>
    by_cases h : live (atBit f i a)
    · have := U_cap b h
      have := V_pin f i a
      omega
    obtain ⟨c,e⟩ := flat_of_dead h
    have p := V_positive liveF
    rw [e,U_flat]
    split <;> omega
  | @ask f j l r p q hp hq =>
    by_cases e : j = i
    · subst j
      cases a
      · exact le_trans (U_lower p) (Nat.le_add_right _ _)
      exact le_trans (U_lower q) (Nat.le_add_left _ _)
    rw [bit_swap f false a e] at hp
    rw [bit_swap f true a e] at hq
    exact (U_step _ _ _).trans (Nat.add_le_add hp hq)

theorem U_pin (b : Bool) (f : Fb I) (i : I) (a : Bool) :
    U b (atBit f i a) ≤ U b f := mark_pin i a (U_realized _ _)

theorem cut_slice {W : Fb I → ℕ}
    (h : ∀ (g : Fb I) i a, W (atBit g i a) ≤ W g)
    (S : Finset I) (z : Input I) (f : Fb I) : W (slice f S z) ≤ W f := by
  have step : ∀ (D : Finset I) (g : Fb I), W (slice g (univ \ D) z) ≤ W g := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro g
      have e : slice g (univ \ ∅) z = g := by
        funext x
        apply congrArg g
        ext i
        simp [splice]
      rw [e]
    | @insert i D notin ih =>
      intro g
      have e : slice g (univ \ insert i D) z =
          slice (atBit g i (z i)) (univ \ D) z := by
        funext x
        apply congrArg g
        ext j
        by_cases a : j = i <;> simp [splice,pin,a]
      rw [e]
      exact (ih _).trans (h g i _)
  have e : univ \ (univ \ S) = S := by ext i; simp
  simpa only [e] using step (univ \ S) f

theorem V_slice (S : Finset I) (z : Input I) (f : Fb I) : V (slice f S z) ≤ V f :=
  cut_slice V_pin S z f

theorem U_slice (b : Bool) (S : Finset I) (z : Input I) (f : Fb I) :
    U b (slice f S z) ≤ U b f := cut_slice (U_pin b) S z f

end Direct.Crown
