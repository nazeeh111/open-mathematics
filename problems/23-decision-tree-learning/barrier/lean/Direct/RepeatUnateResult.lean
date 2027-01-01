import Direct.RepeatUnateWitness
import Direct.RepeatLedgerAccepted

/-!
# The examples-only search on an accurate sample

These conclusions use the same sample for split choices and leaf scores.
The cap applies to the entire reachable dictionary. There is an admitted
witness in that dictionary, and every admitted tree minimizing the scores
satisfies the error guarantee. The accuracy events and the implementation
of minimization are outside this theorem.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Unate
open Cut

variable {I J : Type} [DecidableEq I] [Fintype I] {s r m D L : ℕ} {τ ε : ℚ}
  {F : Face I} {t : DT I} {est : Finset I → Input I → I → ℚ}

/-- Every path in the tree, including its terminal face, lies in U. -/
def Within (U : Finset (Face I)) : Face I → DT I → Prop
  | F, .leaf _ => F ∈ U
  | F, .ask i l r => F ∈ U ∧ Within U (pin F i false) l ∧ Within U (pin F i true) r

theorem within_of_supported {ok : Face I → I → Prop} (here : F ∈ Ledger.dictionary ok)
    (support : Prune.Supported ok F t) : Within (Ledger.dictionary ok) F t := by
  induction t generalizing F with
  | leaf => exact here
  | ask i l r il ir =>
    rw [Prune.Supported] at support
    exact ⟨here, il (Ledger.child_mem here support.1 false) support.2.1,
      ir (Ledger.child_mem here support.1 true) support.2.2⟩

theorem Candidate.within (valid : Candidate est s D m τ t) :
    Within (Ledger.dictionary (Available est D m τ)) blank t :=
  within_of_supported (Ledger.root_mem _) valid.supported

/-- The hypotheses on D, m and L need only their power-of-two inequalities.
Here Q indexes the training words and label gives their observed labels.
The final fraction counts the wrong predictions on the uniform cube. -/
theorem sample_guarantee [Fintype J] {Q : J → Input I} {label : J → Bool}
    (u : IsUnate t.run) (fr : Fresh t blank) (size : t.leaves ≤ s)
    (read : ∀ i, occurs i t ≤ r) (pos : 1 ≤ s) (eps : 0 < ε) (unit : ε ≤ 1)
    (scale : 16*s ≤ ε * 2^D) (popular : m < D → 64*r*D ≤ ε * 2^m)
    (list : 128 * (D:ℚ)^2 ≤ ε * 2^L)
    (moments : GoodMoments t.run Q label D (eta D))
    (labels : GoodLabels t.run Q label D (eta D)) :
    let E := empirical Q label
    let rate := tau D ε
    let U := Ledger.dictionary (Available E D m rate)
    U.card ≤ 1 + 2 * (Fintype.card I)^2 *
      2^(27*D + Ledger.outside D m + 1 + 2 * Ledger.outside D m * L) ∧
    (∃ v, Candidate E s D m rate v ∧ Within U blank v ∧
      Prune.dist t.run v.run ≤ Prune.witnessBound s r m D rate) ∧
    ∀ o, Candidate E s D m rate o →
      (∀ v, Candidate E s D m rate v → score Q label blank o ≤ score Q label blank v) →
      Within U blank o ∧ Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ s ∧
      ((univ.filter fun x => t.run x ≠ o.run x).card : ℚ) / Fintype.card (Input I) < ε := by
  obtain ⟨v, valid, error⟩ := (moments.accurate u).witness (budget_slack pos unit scale)
    fr size (leaf_cap unit scale) read m
  refine ⟨Ledger.signed_cap t m size pos unit scale list u moments,
    ⟨v, valid, valid.within, error⟩, fun o out best =>
    ⟨out.within, out.fresh, out.short, out.size, ?_⟩⟩
  rw [← Prune.dist_card]
  exact examples_accuracy u fr size read pos eps unit scale popular moments labels out best

end Direct.Repetition.Unate
