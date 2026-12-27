import Direct.RelayWords
import Direct.PilotTrace

/-! The two branches of a single fork meet the remaining edge. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Relay
set_option maxHeartbeats 560000

open Direct.Pilot

variable {I : Type} [DecidableEq I] {t : Test I}
  {F : (I → Bool) → Bool} {x y : I → Bool} {D S : Finset I}

/-- After running with both answers at a fork, every coordinate that
is pivotal away from the fork leaves a trace on one of the two paths.
All exterior values can differ between runs. -/
theorem fork_cover (i j : I) (d : i ≠ j)
    (s : depends F S) (p : F x ≠ F y)
    (adj : ∀ k, k ≠ i → x k = y k)
    (run : Bool → (I → Bool)) (reply : ∀ b, run b j = b)
    (faith : ∀ b z, (∀ k ∈ t.seen (run b), z k = run b k) → F z = F (run b))
    (cap : ∀ b, ∀ k ∈ S, k ∈ t.seen (run b) → k = j ∨ k ∈ D) :
    ∃ b, ∃ k ∈ S, k ∈ D ∧ k ∈ t.seen (run b) := by
  let b := x j
  by_contra! h
  have agree (z : I → Bool) (a : z j = b) : F z = F (run b) := by
    let w : I → Bool := fun k => if k ∈ S then z k else run b k
    have eq : F z = F w := s z w (fun k m => (if_pos m).symm)
    rw [eq]
    apply faith
    intro k m
    by_cases e : k ∈ S
    · have jk := (cap b k e m).resolve_right (fun u => h b k e u m)
      subst k
      simp [w,e,a,reply]
    exact if_neg e
  exact p ((agree x rfl).trans (agree y (adj j d.symm).symm).symm)

end Direct.Relay
