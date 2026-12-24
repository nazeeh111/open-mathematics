import Direct.CrownCoordinate

/-! Minimum number of two-leaf parents over every possible next raw test. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I]

inductive Ch : Fb I → ℕ → Prop
  | leaf (b : Bool) : Ch (flat b) 0
  | ask {f : Fb I} (i : I) {l r : ℕ} (zero : Ch (atBit f i false) l)
      (one : Ch (atBit f i true) r) : Ch f (max 1 (l+r))

variable {f : Fb I} {S : Finset I} {k : ℕ}

theorem can_query (h : sees f S) : ∃ k, Ch f k := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨c,e⟩ := flat_of_dead (sees_empty h)
    exact ⟨_,e.symm ▸ Ch.leaf c⟩
  | @insert i S _ step =>
    obtain ⟨l,a⟩ := step (sees_less h false)
    obtain ⟨r,b⟩ := step (sees_less h true)
    exact ⟨_,Ch.ask i a b⟩

theorem pruned (t : Ch f k) (i : I) (a : Bool) :
    ∃ j, j ≤ k ∧ Ch (atBit f i a) j := by
  induction t with
  | leaf c => exact ⟨0,le_rfl,Ch.leaf _⟩
  | @ask f s l r u v p q =>
    by_cases e : s = i
    · subst s
      cases a
      · exact ⟨l,by omega,u⟩
      exact ⟨r,by omega,v⟩
    obtain ⟨d,dl,td⟩ := p
    obtain ⟨b,br,tb⟩ := q
    rw [bit_swap f false a e] at td
    rw [bit_swap f true a e] at tb
    exact ⟨max 1 (d+b),by omega,Ch.ask s td tb⟩

variable [Fintype I]

def V (f : Fb I) := Nat.find (can_query (sees_univ f))

theorem V_realized (f : Fb I) : Ch f (V f) := Nat.find_spec _

theorem V_lower (pr : Ch f k) : V f ≤ k :=
  Nat.find_min' _ pr

theorem V_pin (f : Fb I) (i : I) (a : Bool) :
    V (atBit f i a) ≤ V f := by
  obtain ⟨_,p,t⟩ := pruned (V_realized f) i a
  exact (V_lower t).trans p

theorem V_flat (c : Bool) : V (flat c : Fb I) = 0 :=
  Nat.eq_zero_of_le_zero (V_lower (.leaf c))

theorem V_positive (h : live f) : 1 ≤ V f := by
  suffices ∀ {g : Fb I} {m : ℕ}, Ch g m → live g → 1 ≤ m from
      this (V_realized f) h
  intro g m t a
  cases t with
  | leaf c => exact (dead_flat c a).elim
  | ask => exact le_max_left _ _

theorem V_step (f : Fb I) (i : I) :
    V f ≤ max 1 (V (atBit f i false) + V (atBit f i true)) :=
  V_lower (Ch.ask i (V_realized _) (V_realized _))

end Direct.Crown
