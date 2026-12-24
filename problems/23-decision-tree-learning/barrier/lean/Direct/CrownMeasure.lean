import Direct.CrownCherries

/-! Two directional versions of the optimal number of cherries with the option to stop early. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

inductive Mark (b : Bool) : Fb I → ℕ → Prop
  | leaf (c : Bool) : Mark b (flat c) (if c = b then 1 else 0)
  | stop (f : Fb I) (h : live f) : Mark b f (2 * V f)
  | ask {f : Fb I} (i : I) {l r : ℕ} (zero : Mark b (atBit f i false) l)
      (one : Mark b (atBit f i true) r) : Mark b f (l+r)

variable {b : Bool} {f : Fb I} {k : ℕ}

theorem can_mark (b : Bool) (f : Fb I) : ∃ k, Mark b f k := by
  by_cases h : live f
  · exact ⟨_,Mark.stop f h⟩
  obtain ⟨c,rfl⟩ := flat_of_dead h
  exact ⟨_,Mark.leaf c⟩

def U (b : Bool) (f : Fb I) := Nat.find (can_mark b f)

theorem U_realized (b : Bool) (f : Fb I) : Mark b f (U b f) := Nat.find_spec _
theorem U_lower (t : Mark b f k) : U b f ≤ k := Nat.find_min' _ t

theorem U_cap (b : Bool) (a : live f) : U b f ≤ 2 * V f := U_lower (.stop f a)

theorem U_step (b : Bool) (f : Fb I) (i : I) :
    U b f ≤ U b (atBit f i false) + U b (atBit f i true) :=
  U_lower (Mark.ask i (U_realized _ _) (U_realized _ _))

theorem mark_value (t : Mark b f k) (x : Input I) (v : f x = b) : 1 ≤ k := by
  induction t with
  | leaf c =>
    change c = b at v
    simp [v]
  | stop f a => have := V_positive a; omega
  | ask i _ _ left right =>
    cases e : x i
    · have := left (by rw [← e];simpa only [atBit,pin_self] using v)
      omega
    have := right (by rw [← e];simpa only [atBit,pin_self] using v)
    omega

theorem V_to_mark (t : Mark b f k) : V f ≤ k := by
  induction t with
  | leaf c => rw [V_flat]; omega
  | stop => omega
  | @ask f i l r a c left right =>
    by_cases h : live f
    · obtain ⟨x,p⟩ := live_values h b
      have d := mark_value (.ask i a c) x p
      have := V_step f i
      omega
    obtain ⟨v,rfl⟩ := flat_of_dead h
    rw [V_flat]
    omega

theorem V_le_U (b : Bool) (f : Fb I) : V f ≤ U b f :=
  V_to_mark (U_realized _ _)

theorem U_flat (b c : Bool) : U b (flat c : Fb I) = if c = b then 1 else 0 := by
  have h := U_lower (I := I) (b := b) (Mark.leaf c)
  by_cases e : c = b
  · subst c
    have p := mark_value (U_realized b (flat b : Fb I)) (fun _ => false) rfl
    rw [if_pos rfl] at h ⊢
    omega
  rw [if_neg e] at h ⊢
  omega

end Direct.Crown
