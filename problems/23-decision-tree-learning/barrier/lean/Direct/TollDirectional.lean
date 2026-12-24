import Direct.TollAssigned

/-! A separate directional tree can improve the bound for arbitrary prices. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n t : ℕ} {a : Finset J → ℕ}

theorem mark_pay (smaller : ∀ h : Fb I, valued J h k (U false h))
    (c : Mark false f n) : valued J f (k+1) n := by
  induction c with
  | leaf b => exact valued.dead (dead_flat _)
  | stop f _ => exact valued.cherries I J _ _
  | @ask f r l m lo hi left right =>
    intro S g q a t d cap
    by_cases force : ∃ i, atBit q i false = Crown.flat false
    · obtain ⟨i,e⟩ := force
      have u := U_lower (Mark.ask r lo hi)
      apply debit_singleton d cap e ((d.sufficient e).trans u)
      exact (smaller _).raise ((d.remainder e).trans u)
    by_cases root : ∃ i, r ∈ S i
    · obtain ⟨i,h⟩ := root
      exact raw_split h (fun e => force ⟨i,e⟩) left right d cap
    rw [d.outside root] at left
    exact (left.raise (by omega)) S g q a t d cap

theorem valued.directional (I J : Type) [DecidableEq I] [Fintype I] [DecidableEq J]
    [Fintype J] (k : ℕ) : ∀ h : Fb I, valued J h k (U false h) := by
  induction k with
  | zero => exact fun _ => valued.zero
  | succ k ih => exact fun h => mark_pay ih (U_realized _ h)

theorem Frame.prices (d : Frame S g q f k) (cap : capacity q a t) :
    value a q (costs g) ≤ t * U false f :=
  valued.directional I J k f _ _ _ _ _ d cap

theorem Frame.one_sign (d : Frame S g q f k) (cap : capacity q a t)
    {v : ℕ} (tree : Ch f v) : value a q (costs g) ≤ t * (2*v) :=
  ((valued.cherries I J k f).raise (Nat.mul_le_mul_left 2 (V_lower tree))) _ _ _ _ _ d cap

end Direct.Toll
