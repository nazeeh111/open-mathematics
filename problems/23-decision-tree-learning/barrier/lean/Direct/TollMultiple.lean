import Direct.TollPriority
import Direct.TollExpenses

/-! Charge a mark chosen only at the end of a history, in the original composition or after one failed pin. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] {q : Fb J} {f G : Fb I}
    {S : J → Finset I} {g : J → Fb I} {Z A : Finset J} {p j : J}
    {a u : J → ℕ} {k n t : ℕ} {P B C : Finset I} {x y : Input I}
    {T : L → Finset I} {h : L → Fb I} {r : Fb L} {b : L → ℕ}

theorem Frame.initial_bound (trial : Frame S g q (slice f B x) k)
    (prices : ∀ i, 2^(a i) ≤ U false (g i)^9) :
    total q ∅ a ≤ (2*k*V f)^9 :=
  (trial.ninth prices).trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (V_slice B x f)) 9)

/-- Main estimate at a marked exit. The suffix is charged its full
computed allowance, regardless of its actual execution. -/
theorem marked_exit (trial : Frame S g q (slice f B x) k) (pk : 0 < k)
    (big : 2 ≤ V f) (copies : selections P f A g)
    (fees : ∀ i ∈ A, good (g i) (u i)) (chosen : j ∈ A)
    (retained : p ∈ A) (maximal : u p ≤ u j)
    (condition : p = j → ∃ c z, Span (S j) (g j) f c z)
    (prices : ∀ i, 2^(a i) ≤ U false (g i)^9) (hold : a p = u p - 1)
    (path : Reaches q k p ∅ Z a n) (off : p ∉ Z)
    (rest : Frame T h r G k) (charges : ∀ i, 2^(b i) ≤ U false (h i)^9)
    (meeting : Split (S p) (g p) (meetSides G) (slice f C y)) (pin : t ≤ 1) :
    paid f (u p + billed k (t+n+limit k (total r ∅ b))) := by
  obtain ⟨m,bound⟩ := some_ceiling big
  have credit := copies.protect trial.blocks bound big (fun i _ => trial.on i) fees
    chosen retained maximal condition
  have rate := outstanding (fees p retained) (trial.on p)
  have suffix := (Nat.mul_le_mul_left _ rate).trans
    (side_term (rest.ninth charges) (on_and meeting))
  exact bound.finish pk path off (trial.initial_bound prices) hold suffix le_rfl credit pin

theorem plain_exit (trial : Frame S g q (slice f B x) k) (pk : 0 < k)
    (big : 2 ≤ V f) (prices : ∀ i, 2^(a i) ≤ U false (g i)^9)
    (path : Play q k ∅ Z a n)
    (rest : Frame T h r (slice f C y) k) (charges : ∀ i, 2^(b i) ≤ U false (h i)^9)
    (pin : t ≤ 1) :
    paid f (billed k (t+n+limit k (total r ∅ b))) := by
  obtain ⟨m,bound⟩ := some_ceiling big
  exact bound.no_mark pk big path (trial.initial_bound prices)
    (rest.initial_bound charges) le_rfl pin

end Direct.Toll
