import Direct.AnchorPlan

/-! Except for three input events, a wrong answer requires too few zero replies. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

namespace Hunt
variable {I K : Type} [DecidableEq I] [Field K]

def chooseAt {d : ℕ} {E : Finset I} {H : Finset (Finset I)}
    (ok : ∃ i, viable d E H i) := Classical.choose ok

theorem visit {d : ℕ} (n : ℕ) (p : Map I K) {E : Finset I}
    {H : Finset (Finset I)} (live : H.Nonempty) (ok : ∃ i, viable d E H i)
    (y : Input I) (k : ℕ) :
    let i := chooseAt ok
    let nextTree := moveTo d n p E H i y
    (plan d (n+1) p E H).run y = nextTree.run y ∧
    (scarce (n+1) k (plan d (n+1) p E H) y ↔
      scarce n (if y i then k else k-1) nextTree y) := by
  rw [plan,if_pos live,dif_pos ok]
  cases q : y (Classical.choose ok) <;>
    simp [chooseAt,moveTo,scarce,UniformBarrier.Tree.run,q]

theorem finish {d n : ℕ} (p : Map I K) (E : Finset I) (y : Input I) :
    (plan d n p E ∅).run y = decide (p ∅ ≠ 0) := by
  cases n <;> simp [plan,UniformBarrier.Tree.run]

variable [Fintype I]

theorem false_early {t : DT I} {d : ℕ} {a y : Input I}
    (easy : ¬reachable t d (a,y)) (safe : ¬dangerous K t d (y,a))
    (quiet : ¬liveHigh K t d (y,a)) (n : ℕ)
    {z k : ℕ} {E : Finset I} {H : Finset (Finset I)}
    (hist : Trace d (lifted K t a) (full y) E H z)
    (quota : (d-1)^(z+k) * (start d (lifted K t a)).card < d^(z+k)) :
    let P := fixAt E (full y) (low (6*d) (lifted K t a))
    (plan d n P E H).run y ≠ decide (lifted K t a (full y) ≠ 0) →
      scarce n k (plan d n P E H) y := by
  induction n generalizing E H z k with
  | zero =>
    intro P bad
    change 0 < k
    by_contra! h
    have eq : k = 0 := Nat.eq_zero_of_le_zero h
    rw [eq,Nat.add_zero] at quota
    have e : P ∅ = _ := (traversal easy safe quiet hist).2 (.inr quota)
    exact bad (by simp [plan,UniformBarrier.Tree.run,e])
  | succ n ih =>
    intro P bad
    have info := traversal easy safe quiet hist
    have pos : H.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      have e : P ∅ = _ := info.2 (.inl he)
      exact bad (by rw [he,finish,e])
    have kp : 0 < k := by
      by_contra! h
      have eq : k = 0 := Nat.eq_zero_of_le_zero h
      rw [eq,Nat.add_zero] at quota
      exact (nonempty_iff_ne_empty.mp pos) (exhausted (budgets hist) quota)
    have ok : ∃ i, viable d E H i := info.1 pos
    let i := chooseAt ok
    have v : viable d E H i := Classical.choose_spec ok
    have step := visit n P pos ok y k
    apply step.2.mpr
    rw [step.1] at bad
    have expand : moveTo d n P E H i y = _ :=
      branch_eq d n (low (6*d) (lifted K t a)) H v.1 y
    change (moveTo d n P E H i y).run y ≠ _ at bad
    change scarce n (if y i then k else k-1) (moveTo d n P E H i y) y
    rw [expand] at bad ⊢
    apply ih (.move hist pos v.1 v.2) _ bad
    have same : (if i ∈ full y then z else z+1) +
        (if y i then k else k-1) = z+k := by
      cases e : y i <;> simp [full,e]
      omega
    simpa only [same] using quota

end Hunt

end Direct.Anchor
