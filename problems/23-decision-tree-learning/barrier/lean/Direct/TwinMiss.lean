import Direct.TwinReserve

/-! A previously unbought third position is paid on the same extension as the two expensive positions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Twin
set_option maxHeartbeats 480000

open Direct.Pilot Direct.Relay
variable {I : Type} [DecidableEq I] {C K x : I → Bool} {t : Test I}
  {d V : ℝ} {w : I → ℝ} {D G J U : Finset I} {j : I}

/-- A pair of expensive positions with a third position in U still
unbought. This is the case in which the slack for the outside pair
alone would not cover all the real prefix mistakes. -/
theorem third_free (ref : Capacity t C w V)
    (p : pressure t G (t.front K x)) (big : ∀ g ∈ G, V - d ≤ w g)
    (cost : ∀ a ∈ J, d < w a) (out : Disjoint J G) (relevant : J.Nonempty)
    (inside : j ∈ U) (miss : j ∉ D) (actual : ∀ a ∈ U, a ∈ t.front K x → a ∈ D)
    (past : D ⊆ t.front K x) (hit : face (insert j J).toList (label t) x ≠ 0) :
    (t.paid C K x : ℝ) + (∑ i ∈ D, w i) + (∑ i ∈ insert j J, w i) ≤ 1+V ∧
      ∀ g ∈ G, t.query K x ≠ some g := by
  have free : Disjoint (insert j J) (t.front K x) := by
    apply disjoint_left.mpr
    intro i ok ask
    rcases mem_insert.mp ok with rfl | hi
    · exact miss (actual _ inside ask)
    exact not_spent ref p big (fun h => disjoint_left.mp out hi h) (cost i hi) ask
  constructor
  · have e := (reserve_face ref past free hit).2
    linarith only [e]
  intro g hg tried
  obtain ⟨a,ha⟩ := relevant
  obtain ⟨z,agree,seen,_⟩ := extend_face C free hit
  have ag : a ≠ g := by
    intro e
    exact disjoint_left.mp out ha (e.symm ▸ hg)
  have az := seen (mem_union.mpr (Or.inr (mem_insert_of_mem ha)))
  have bad := no_pair ref az (next_seen tried agree) ag
  linarith only [bad,cost a ha,big g hg]

end Direct.Twin
