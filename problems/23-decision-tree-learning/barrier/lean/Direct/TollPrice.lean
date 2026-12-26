import Direct.TollJoin

/-! Directional products against an unrestricted tree, even across interleaved probes. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f g h : Fb I}
    {i : I} {S : Finset I} {n l r : ℕ}

def coversOR (f : Fb I) (n : ℕ) : Prop :=
  ∀ T a b, Apart T a b f → live f → U false a * U false b ≤ n

theorem Apart.split_left (d : Apart S g h f) (a : live h) (inside : i ∈ S)
    (L : coversOR (atBit f i false) l) (R : coversOR (atBit f i true) r) :
    U false g * U false h ≤ l + r := by
  have part (b : Bool) (z : ℕ) (p : coversOR (atBit f i b) z) :
      U false (atBit g i b) * U false h ≤ z := by
    have q := d.pin inside b
    rcases q.open_right a with active|empty
    · exact p _ _ _ q active
    simp [empty]
  apply le_trans (Nat.mul_le_mul_right (U false h) (U_step false g i))
  rw [Nat.add_mul]
  exact Nat.add_le_add (part _ _ L) (part _ _ R)

theorem split_cover (i : I) (L : coversOR (atBit f i false) l)
    (R : coversOR (atBit f i true) r) (size : l+r ≤ n)
    (cost : live f → U false f ≤ n) : coversOR f n := by
  intro T u v d p
  by_cases a : live u
  · by_cases b : live v
    · apply le_trans _ size
      by_cases atHome : i ∈ T
      · exact d.split_left b atHome L R
      rw [Nat.mul_comm]
      exact d.swap.split_left a (by simp [atHome]) L R
    rw [Nat.mul_comm]
    exact (d.swap.dead b).trans (cost p)
  exact (d.dead a).trans (cost p)

theorem cover_cherries (t : Ch f n) : coversOR f (2*n) := by
  induction t with
  | leaf b => exact fun _ _ _ _ h => (dead_flat b h).elim
  | @ask f i l r a b left right =>
    apply split_cover i left right (by omega)
    intro p
    exact (U_cap false p).trans (Nat.mul_le_mul_left 2 (V_lower (.ask i a b)))

theorem cover_direction (t : Mark false f n) : coversOR f n := by
  induction t with
  | leaf c => exact fun _ _ _ _ h => (dead_flat c h).elim
  | stop f _ => exact cover_cherries (V_realized f)
  | @ask f i l r a b left right =>
    exact split_cover i left right le_rfl (fun _ => U_lower (.ask i a b))

theorem Apart.bound (d : Apart S g h f) : U false g * U false h ≤ U false f := by
  by_cases a : live h
  · rcases d.open_right a with liveF|v
    · exact cover_direction (U_realized false f) _ _ _ d liveF
    simp [v]
  rw [Nat.mul_comm]
  exact d.swap.dead a

end Direct.Toll
