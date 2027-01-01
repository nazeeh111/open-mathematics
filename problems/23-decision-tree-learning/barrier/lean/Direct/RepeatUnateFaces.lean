import Direct.RepeatUnateSplit
import Direct.RepeatPruneMass
import Direct.RepeatPruneTrace

/-!
# The same split rule on the faces used for pruning

A partial assignment has a canonical word obtained by filling its free
positions with zero. The pivotal counts using that word are the joint
probabilities used in the pruning proof. A pruning certificate therefore
gives an entire tree supported by the estimated tests, provided unmarked
occurrences have the required popularity in the original tree.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Unate
open Cut

variable {I : Type} [DecidableEq I] [Fintype I] {D m : ℕ} {τ η : ℚ}
  {F A : Face I} {i : I} {est : Finset I → Input I → I → ℚ} {f : Input I → Bool}
  {M : Prune.Marking I} {t o : DT I}

def pattern (F : Face I) : Input I := Prune.write F (fun _ => false)

omit [DecidableEq I] in
theorem fits_iff (F : Face I) (x : Input I) :
    Fits F x ↔ Agrees (Prune.pins F) x (pattern F) := by
  have fill : Fits F (pattern F) := Prune.write_fits _ _
  constructor
  · intro h j hj
    have ne := (mem_filter.mp hj).2
    cases e : F j with
    | none => exact (ne e).elim
    | some b => exact (h j b e).trans (fill j b e).symm
  intro h j b e
  exact (h j (by simp [Prune.pins, e])).trans (fill j b e)

theorem cube_eq (F : Face I) : cube F = Pivot.face (Prune.pins F) (pattern F) := by
  ext x
  simp only [cube, Pivot.face, mem_filter, fits_iff]

theorem joint_eq (f : Input I → Bool) (F : Face I) (i : I) :
    Prune.joint f F i = mass f (Prune.pins F) (pattern F) i := by
  rw [Prune.joint, cube_eq]
  rfl

theorem influence_eq (f : Input I → Bool) (free : F i = none) :
    Prune.influence f F i = influence f (Prune.pins F) (pattern F) i := by
  rw [Prune.influence_eq f free, joint_eq]
  rfl

def Available (est : Finset I → Input I → I → ℚ) (D m : ℕ) (τ : ℚ) (F : Face I) (i : I) : Prop :=
  Accepted est D m τ (Prune.pins F) (pattern F) i

theorem Available.reliable (pass : Available est D m τ F i) (acc : Accurate f est D η)
    (h : Slack D τ η) :
    F i = none ∧ τ / 2 ≤ Prune.influence f F i ∧
    1 / 2^(3*D) ≤ Prune.joint f F i ∧
    (m < D → Prune.joint f blank i / 2^(m+2) ≤ Prune.joint f F i) := by
  unfold Available at pass
  have free : F i = none := by
    by_contra live
    exact pass.free (mem_filter.mpr ⟨mem_univ _, live⟩)
  obtain ⟨strong, raw, popular⟩ := pass.reliable acc h
  rw [influence_eq f free, joint_eq f F i, Prune.joint_blank]
  refine ⟨free, strong, (raw_iff _ _ _ _ _).mpr raw, fun small => ?_⟩
  have rel := (popular_iff _ _ _ _ _).mpr (popular small)
  rw [mass_empty] at rel
  exact rel

/-- Unmarked occurrences pass after dropping earlier pins, whenever
the retained face is still eligible for a split. -/
theorem available_of_kept (acc : Accurate f est D η) (h : Slack D τ η)
    (width : Prune.width F < D) (pins : Prune.Under F A) (free : A i = none)
    (strong : τ ≤ Prune.influence f F i)
    (popular : m < D → Prune.joint f blank i / 2^m ≤ Prune.joint f A i) :
    Available est D m τ F i := by
  have unused := pins.free free
  rw [influence_eq f unused] at strong
  have fresh : i ∉ Prune.pins F := by simp [Prune.pins, unused]
  have same : Agrees (Prune.pins F) (pattern F) (pattern F) := fun _ _ => rfl
  refine retained acc h width fresh (Subset.refl _) same strong (fun small => ?_)
  apply (popular_iff f _ _ i m).mp
  have joint := (popular small).trans (Prune.joint_mono f pins i)
  rw [Prune.joint_blank, joint_eq] at joint
  rw [mass_empty]
  exact joint

/-- The cutoff is imposed only on the retained assignment. Thus an
admission claim quantified over all original faces suffices. -/
theorem admits (acc : Accurate f est D η) (h : Slack D τ η)
    (popular : ∀ p A i, ¬ M p A i → m < D →
      Prune.joint f blank i / 2^m ≤ Prune.joint f A i) :
    Prune.Admits (fun F i => Prune.width F < D → Available est D m τ F i) f τ M := by
  intro p A F i pins free keep _ strong width
  exact available_of_kept acc h width pins free strong (popular p A i keep)

theorem supported_of_width {ok : Face I → I → Prop} (fr : Fresh t F)
    (short : Prune.width F + depth t ≤ D)
    (support : Prune.Supported (fun G j => Prune.width G < D → ok G j) F t) :
    Prune.Supported ok F t := by
  induction t generalizing F with
  | leaf => exact True.intro
  | ask i l r il ir =>
    rw [Fresh] at fr
    rw [depth] at short
    rw [Prune.Supported] at support ⊢
    refine ⟨support.1 (by omega), il fr.2.1 ?_ support.2.1, ir fr.2.2 ?_ support.2.2⟩
    · rw [Prune.width_pin fr.1]; omega
    rw [Prune.width_pin fr.1]; omega

/-- Every question of the certified tree passes the empirical tests on
its actual path. Skipped answers do not enter those tests. -/
theorem trim_supported (acc : Accurate f est D η) (h : Slack D τ η)
    (popular : ∀ p A i, ¬ M p A i → m < D →
      Prune.joint f blank i / 2^m ≤ Prune.joint f A i)
    (trim : Prune.Trim f τ M blank blank D t o) :
    Prune.Supported (Available est D m τ) blank o := by
  apply supported_of_width trim.fresh _ (trim.supported (admits acc h popular))
  simpa only [Prune.width_blank, zero_add] using trim.depth_le

end Direct.Repetition.Unate
