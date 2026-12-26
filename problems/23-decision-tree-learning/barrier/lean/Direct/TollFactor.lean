import Direct.TollMust

/-! Induction step at a logical conjunction factor. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {q : Fb J} {f : Fb I} {S : J → Finset I} {g : J → Fb I}
    {k n : ℕ} {i : J}

def bounded (J : Type) [DecidableEq J] [Fintype J] (f : Fb I) (k n : ℕ) : Prop :=
  ∀ S : J → Finset I, ∀ u q, Frame S u q f k → budget q (costs u) ≤ 2*k*n

omit [Fintype J] in
theorem Frame.keep (d : Frame S g q f k) (e : atBit q i false = Crown.flat false) :
    V (g i) ≤ V f := by
  have a := d.forced e
  have r : V (g i) * V (highPart q g i) ≤ V f := by
    simpa [meetSides,V_flat] using dominant_product a
  by_cases p : live (highPart q g i)
  · exact (Nat.le_mul_of_pos_right _ (V_positive p)).trans r
  obtain ⟨c,t⟩ := flat_of_dead p
  have v := (d.lower e).full
  rw [t] at v
  change c = true at v
  have eq : f = g i := by
    funext x
    rw [a.run,t,v]
    cases g i x <;> rfl
  rw [eq]

theorem Frame.forced_step (d : Frame S g q f (k+1))
    (e : atBit q i false = Crown.flat false)
    (smaller : ∀ h : Fb I, bounded J h k (V h)) :
    budget q (costs g) ≤ 2*(k+1)*V f := by
  have m := forced_cost (costs g) e
  have main := d.lower e
  have a := smaller _ _ _ _ main
  have prod : V (g i) * V (highPart q g i) ≤ V f := by
    simpa [meetSides,V_flat] using dominant_product (d.forced e)
  have other : V (highPart q g i) ≤ V f :=
    (Nat.le_mul_of_pos_left _ (V_positive (d.on i))).trans prod
  have price : costs g i ≤ 2 * V f :=
    (U_cap false (d.on i)).trans (Nat.mul_le_mul_left 2 (d.keep e))
  apply m.trans
  apply le_trans (Nat.add_le_add price (a.trans (Nat.mul_le_mul_left (2*k) other)))
  exact le_of_eq (by ring)

end Direct.Toll
