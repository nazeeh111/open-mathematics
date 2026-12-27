import Direct.TwinSeal

/-! A common positive price in a one-step extension leaves room for the last probe. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot
variable {I : Type} [DecidableEq I] {C K x y : I → Bool} {t : Test I}
  {d V m : ℝ} {j : I} {w : I → ℝ} {A G : Finset I}

/-- All charges before the very last question must already fit on the
witnessing continuation. That question itself may be the last data call. -/
theorem last_step (ref : Capacity t C w V)
    (live : t.query K x ≠ none) (agrees : ∀ i ∈ t.front K x, x i = y i)
    (prior : A ⊆ t.seen y) (giant : j ∈ t.seen y) (off : j ∉ A)
    (big : V - d ≤ w j) (billed : m ≤ (t.paid C K x : ℝ)+1) :
    (∑ i ∈ A, w i) ≤ d ∧ m + (∑ i ∈ A, w i) ≤ 1+d := by
  have f := add_one ref.positive off prior giant
  constructor
  · linarith only [f,big,ref.hard y]
  linarith only [f,big,billed,ref.live K x y live agrees]

/-- If an outside test was made under pressure, it had an extension
with the large position, regardless of the answer subsequently used. -/
def pressure (t : Test I) (G P : Finset I) :=
  ∀ i ∈ P, i ∉ G → ∃ y g, g ∈ G ∧ i ∈ t.seen y ∧ g ∈ t.seen y

theorem not_spent {P : Finset I} {i : I} (ref : Capacity t C w V)
    (early : pressure t G P) (big : ∀ g ∈ G, V - d ≤ w g)
    (out : i ∉ G) (large : d < w i) : i ∉ P := by
  intro yes
  obtain ⟨z,g,a,b,c⟩ := early i yes out
  have u := no_pair ref b c (fun e => out (e.symm ▸ a))
  linarith only [u,large,big g a]

omit [DecidableEq I] in
theorem unfrozen {i : I} (pos : ∀ j, 0 ≤ w j)
    (cost : (∑ k ∈ A, w k) ≤ d) (upper : d < w i) : i ∉ A := by
  intro h
  have low := contained pos (singleton_subset_iff.mpr h)
  rw [sum_singleton] at low
  exact (not_lt_of_ge (low.trans cost)) upper

end Direct.Twin
