import Direct.TollCount
import Direct.TollShort

/-! Each zero exit consumes a unit from a short certificate on the opposite path. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fb I}
    {n u v k : ℕ} {a b : Bool} {i : I}

theorem spent_exit (p : live f) (h : short f k) (t : Ch (atBit f i a) u)
    (x : live (atBit f i a)) (dead : ¬live (atBit f i b))
    (hyp : ∀ {r}, live (atBit f i a) → short (atBit f i a) r →
      (zeros (atBit f i a)).card ≤ r*u) :
    (zeros (atBit f i a)).card + (zeros (atBit f i b)).card ≤ k*u := by
  obtain ⟨v,e⟩ := flat_of_dead dead
  rw [e]
  cases v
  · have left := hyp x (h.spend e a)
    have step := (V_positive x).trans (V_lower t)
    have add : (k-1)*u + u = k*u := by
      rw [← Nat.succ_mul]
      congr 1
      have := h.pos p
      omega
    have := zeros_all (I := I)
    omega
  rw [zeros_none,Nat.add_zero]
  exact hyp x (h.limit i a)

theorem zero_bound (t : Ch f n) (p : live f) (h : short f k) : (zeros f).card ≤ k*n := by
  induction t generalizing k with
  | leaf c => exact (dead_flat _ p).elim
  | @ask f i l r t₀ t₁ left right =>
    apply le_trans (zeros_query f i)
    by_cases u : live (atBit f i false)
    · by_cases v : live (atBit f i true)
      · have a := left u (h.limit i false)
        have b := right v (h.limit i true)
        apply le_trans (Nat.add_le_add a b)
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (le_max_right _ _)
      exact (spent_exit p h t₀ u v @left).trans (Nat.mul_le_mul_left _ (by omega))
    by_cases v : live (atBit f i true)
    · rw [Nat.add_comm]
      exact (spent_exit p h t₁ v u @right).trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨x,e⟩ := flat_of_dead u
    obtain ⟨y,d⟩ := flat_of_dead v
    by_cases same : y = x
    · subst y
      exact ((dead_flat x) ((join_uniform e d) ▸ p)).elim
    rw [e,d]
    have le : 1 ≤ k * max 1 (l+r) := by
      exact (h.pos p).trans (Nat.le_mul_of_pos_right _ (by omega))
    have s := zeros_all (I := I)
    have z := zeros_none (I := I)
    cases x <;> cases y <;> first | contradiction | omega

theorem short.bound (p : live f) (h : short f k) : (zeros f).card ≤ k * V f :=
  zero_bound (V_realized f) p h

end Direct.Toll
