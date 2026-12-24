import Direct.CrownGain
import Direct.CrownTwice
import Direct.CrownMultiply

/-! The cost comparison for a dominant chain or an expensive slot with two units of side complexity. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {f J : Fb I} {Q : Bool → Fb I}
    {b : Bool} {S : Finset I} {m n : ℕ}

theorem loose_branch (big : 2 ≤ V f) (h : good J n)
    (le : bank J ≤ bank f) : paid f n := by
  rcases h with ⟨_,rfl⟩|⟨_,v⟩|⟨_,t⟩
  · exact (paid_two big).weaker (by decide)
  · exact (paid_two big).weaker (by omega)
  exact t.more le

theorem plus_branch (big : 2 ≤ V f) (h : good J n)
    (le : 2 ≤ V J → 2 * bank J ≤ bank f) : paid f (n+1) := by
  rcases h with ⟨_,rfl⟩|⟨_,v⟩|⟨cost,t⟩
  · exact (paid_two big).weaker (by decide)
  · exact (paid_two big).weaker (by omega)
  exact t.plus (le cost)

theorem Split.easy (h : Split S J Q f) (act : live J) (big : 2 ≤ V f) (b : Bool)
    (q : good (Q b) n) : paid f n :=
  loose_branch big q (bank_compare (h.V_answer act b) (h.U_answer act b))

theorem Split.unit (h : Split S J Q f) (big : 2 ≤ V f) (two : 2 ≤ U b J)
    (q : good (Q b) n) : paid f (n+1) := by
  apply plus_branch big q
  intro cost
  have p := positive_live (f := Q b) (by omega)
  have a := active_of_two two
  exact bank_double (h.V_answer a b) (dominant_transfer h two p)
    (dominant_double h two p) (h.U_answer a _ _)

theorem heavy_add {g : Fb I} (x : paid J n) (y : paid g m)
    (a : 0 < V J) (p : 0 < V g) (h : V J * V g ≤ V f) :
    paid f (n+m+2) := by
  have t := (Nat.mul_le_mul (show 2^(n+6) ≤ bank J from x)
    (show 2^(m+6) ≤ bank g from y)).trans (bank_product a p h)
  rw [← pow_add, show n+6+(m+6) = 4+(n+m+2+6) by omega,pow_add] at t
  exact Nat.le_of_mul_le_mul_left t (by decide)

theorem Split.heavy (h : Split S J Q f) (big : 2 ≤ V J)
    (both : 2 ≤ V (Q false) + V (Q true)) (c : paid J n) (p : good (Q b) m) :
    paid f (n+m) := by
  have x := dominant_product h
  rcases lt_or_ge (V (Q b)) 2 with a|a
  · have bound : m ≤ 1 := by unfold good at p; omega
    have ge : 2 * V J ≤ V f := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ both).trans x
    exact (c.plus (bank_half (by omega) ge)).weaker (by omega)
  have q : paid (Q b) m := by rcases p with p|p|p <;> first | exact p.2 | omega
  have e : V (Q b) ≤ V (Q false) + V (Q true) := by cases b <;> omega
  exact (heavy_add c q (by omega) (by omega)
    ((Nat.mul_le_mul_left _ e).trans x)).weaker (by omega)

end Direct.Crown
