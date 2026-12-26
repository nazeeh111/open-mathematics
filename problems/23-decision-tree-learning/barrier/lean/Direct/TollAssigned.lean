import Direct.TollDebit

/-! Cherries control the weighted sum with the local intersection budget. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n : ℕ}

theorem valued.zero : valued J f 0 n := by
  intro S g q a t d localBound
  have dead : ¬live f := by
    rintro ⟨x,y,e⟩
    have h : live q :=
      ⟨(fun j => g j x),(fun j => g j y),by rw [← d.law,← d.law];exact e⟩
    have := d.small.pos h
    omega
  exact valued.dead dead S g q a t d localBound

theorem cherry_pay (smaller : ∀ h : Fb I, valued J h k (2*V h)) (c : Ch f n) :
    valued J f (k+1) (2*n) := by
  induction c with
  | leaf b => exact valued.dead (dead_flat _)
  | @ask f r l m lo hi left right =>
    intro S g q a t d cap
    by_cases force : ∃ i, atBit q i false = Crown.flat false
    · obtain ⟨i,e⟩ := force
      have v := V_lower (Ch.ask r lo hi)
      have price := (U_cap false (d.on i)).trans
        (Nat.mul_le_mul_left 2 ((d.keep e).trans v))
      have high : V (highPart q g i) ≤ V f :=
        (d.forced e).V_answer (d.on i) true
      apply debit_singleton d cap e price
      exact (smaller _).raise (Nat.mul_le_mul_left 2 (high.trans v))
    by_cases root : ∃ i, r ∈ S i
    · obtain ⟨i,h⟩ := root
      apply (raw_split h (fun e => force ⟨i,e⟩) left right d cap).trans
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _))
    rw [d.outside root] at left
    exact (left.raise (by omega)) S g q a t d cap

theorem valued.cherries (I J : Type) [DecidableEq I] [Fintype I] [DecidableEq J]
    [Fintype J] (k : ℕ) : ∀ h : Fb I, valued J h k (2*V h) := by
  induction k with
  | zero => exact fun _ => valued.zero
  | succ k ih => exact fun h => cherry_pay ih (V_realized h)

end Direct.Toll
