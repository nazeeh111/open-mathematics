import Direct.RepeatPruneCube

/-!
# Certificates of pruning

A mark may depend on the full original address, including all skipped
answers. An internal test can disappear only by promotion of a single
child, or at the depth cutoff. The certificate records both faces at
each retained test and identifies the original test it came from.
-/

open UniformBarrier
noncomputable section
namespace Direct.Repetition.Prune
open Cut

/-- A marking of vertices by their original paths. -/
abbrev Marking (I : Type) := List Bool → Face I → I → Prop

variable {I : Type} [DecidableEq I] [Fintype I]
  {A F : Face I} {i : I} {f : Input I → Bool} {τ : ℚ}
  {t o : DT I} {M : Marking I} {d : ℕ} {ok : Face I → I → Prop}

def side (M : Marking I) (b : Bool) : Marking I := fun p => M (b :: p)

def Pass (f : Input I → Bool) (τ : ℚ) (M : Marking I) (A F : Face I) (i : I) : Prop :=
  ¬ M [] A i ∧ τ ≤ influence f A i ∧ τ ≤ influence f F i

inductive Trim (f : Input I → Bool) (τ : ℚ) :
    Marking I → Face I → Face I → ℕ → DT I → DT I → Prop where
  | leaf {M A F d b} : Trim f τ M A F d (.leaf b) (.leaf b)
  | stop {M A F i l r} : Trim f τ M A F 0 (.ask i l r) (.leaf false)
  | keep {M A F d i l r u v} (pins : Under F A) (free : A i = none)
      (pass : Pass f τ M A F i)
      (lo : Trim f τ (side M false) (pin A i false) (pin F i false) d l u)
      (hi : Trim f τ (side M true) (pin A i true) (pin F i true) d r v) :
      Trim f τ M A F (d+1) (.ask i l r) (.ask i u v)
  | left {M A F d i l r u} (fail : ¬ Pass f τ M A F i)
      (lo : Trim f τ (side M false) (pin A i false) F d l u) :
      Trim f τ M A F (d+1) (.ask i l r) u
  | right {M A F d i l r v} (fail : ¬ Pass f τ M A F i)
      (hi : Trim f τ (side M true) (pin A i true) F d r v) :
      Trim f τ M A F (d+1) (.ask i l r) v

theorem Trim.fresh (h : Trim f τ M A F d t o) : Fresh o F := by
  induction h with
  | leaf | stop => exact True.intro
  | keep u e _ _ _ l r => exact ⟨u.free e,l,r⟩
  | left _ _ h | right _ _ h => exact h

theorem Trim.depth_le (h : Trim f τ M A F d t o) : depth o ≤ d := by
  induction h with
  | leaf | stop => exact Nat.zero_le _
  | keep _ _ _ _ _ l r => exact Nat.succ_le_succ (max_le l r)
  | left _ _ h | right _ _ h => exact Nat.le_succ_of_le h

omit [DecidableEq I] [Fintype I] in
private theorem positive_leaves (t : DT I) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | ask i l r il _ => exact Nat.add_pos_left il _

theorem Trim.leaves_le (h : Trim f τ M A F d t o) : o.leaves ≤ t.leaves := by
  induction h with
  | leaf => exact le_rfl
  | stop => exact positive_leaves _
  | keep _ _ _ _ _ l r => exact Nat.add_le_add l r
  | left _ _ h => exact h.trans (Nat.le_add_right _ _)
  | right _ _ h => exact h.trans (Nat.le_add_left _ _)

theorem Trim.occurs_le (h : Trim f τ M A F d t o) (j : I) :
    occurs j o ≤ occurs j t := by
  induction h with
  | leaf => exact le_rfl
  | stop => exact Nat.zero_le _
  | keep _ _ _ _ _ l r => exact Nat.add_le_add_left (Nat.add_le_add l r) _
  | left _ _ h => exact (h.trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  | right _ _ h => exact (h.trans (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)

/-- The actual tree uses only available splits along its own paths. -/
def Supported (ok : Face I → I → Prop) : Face I → DT I → Prop
  | _, .leaf _ => True
  | F, .ask i l r => ok F i ∧ Supported ok (pin F i false) l ∧ Supported ok (pin F i true) r

/-- An admission rule covers all tests that can be retained. -/
def Admits (ok : Face I → I → Prop) (f : Input I → Bool) (τ : ℚ) (M : Marking I) : Prop :=
  ∀ p A F i, Under F A → A i = none → ¬ M p A i →
    τ ≤ influence f A i → τ ≤ influence f F i → ok F i

theorem Admits.child (a : Admits ok f τ M) (b : Bool) : Admits ok f τ (side M b) :=
  fun p => a (b :: p)

theorem Trim.supported (h : Trim f τ M A F d t o) (a : Admits ok f τ M) :
    Supported ok F o := by
  induction h with
  | leaf | stop => exact True.intro
  | keep u e pass _ _ l r =>
    exact ⟨a [] _ _ _ u e pass.1 pass.2.1 pass.2.2,l (a.child false),r (a.child true)⟩
  | left _ _ l => exact l (a.child false)
  | right _ _ r => exact r (a.child true)

theorem Trim.strong (h : Trim f τ M A F d t o) :
    Supported (fun G j => G j = none ∧ τ ≤ influence f G j) F o :=
  h.supported fun _ _ _ _ u e _ _ strong => ⟨u.free e,strong⟩

/-- Probability of an unresolved stop under fair original answers. -/
def unresolved : DT I → ℕ → ℚ
  | .leaf _, _ => 0
  | .ask _ _ _, 0 => 1
  | .ask _ l r, d + 1 => (unresolved l d + unresolved r d) / 2

omit [DecidableEq I] [Fintype I] in
theorem unresolved_bound (t : DT I) (d : ℕ) : unresolved t d ≤ (t.leaves : ℚ) / 2^d := by
  induction t generalizing d with
  | leaf => exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  | ask i l r il ir =>
    cases d with
    | zero =>
      rw [unresolved,pow_zero,div_one]
      exact Nat.one_le_cast.mpr (positive_leaves _)
    | succ d =>
      rw [unresolved,Tree.leaves,Nat.cast_add,pow_succ,← div_div,add_div (l.leaves : ℚ) (r.leaves : ℚ)]
      exact div_le_div_of_nonneg_right (add_le_add (il d) (ir d)) zero_le_two

end Direct.Repetition.Prune
