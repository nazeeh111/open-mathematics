import Direct.SectionSkipFaces
import Direct.SectionFitIncreasing

/-!
# Fitting a tree from the available batches

The fit receives the menu, the budgets and a finite sample. No group,
logical tree, virtual word or comparison subtree is supplied. Building
the menu is separate. The cached bound includes any earlier requests
used to build it on an increasing target.
-/

open Finset UniformBarrier
namespace Direct.Section.Skip
open Direct.Fit Repetition.Cut Repetition.Prune
open Direct.Section.Fit

variable {I J : Type} [Fintype I] [LinearOrder I] {F : Face I} {u : DT I}
    {P : Face I → DT I → Prop} {U : Finset (Face I)} {S : Finset I}
    {menu : Face I → List (Finset I)} {b m q n s : ℕ}
    {G : J → Input I → Bool} {B : J → Finset I} {Good : Face I → Prop}
    {W : Fin n → Input I} {θ σ : ℚ}

/-- All partial assignments suffice, independently of the order chosen
for the real questions. -/
theorem ReadBatch.supported (read : ReadBatch P F S u)
    (cover : ∀ A ⊆ S, ∀ w, assign F A w ∈ U)
    (tail : ∀ x v, P (assign F S x) v →
      Supported (fun H i => allow U H i = true) (assign F S x) v) :
    Supported (fun H i => allow U H i = true) F u := by
  induction read with
  | done next =>
    simpa only [assign_empty] using tail (fun _ => false) _ (by
      rw [assign_empty]
      exact next)
  | @ask F i S l r _ new _ _ il ir =>
    have lower (v : Bool) (A : Finset I) (sub : A ⊆ S) (w : Input I) :
        assign (pin F i v) A w ∈ U := by
      rw [assign_pin (show i ∉ A from fun h => new (sub h))]
      exact cover _ (insert_subset_insert i sub) _
    have atEnd (v : Bool) (x : Input I) (o : DT I) (h : P (assign (pin F i v) S x) o) :
        Supported (fun H j => allow U H j = true) (assign (pin F i v) S x) o := by
      rw [assign_pin new] at h ⊢
      exact tail _ _ h
    refine ⟨allow_iff.mpr ?_, il (lower false) (atEnd false), ir (lower true) (atEnd true)⟩
    intro v
    simpa only [assign_empty] using lower v ∅ (empty_subset _) (fun _ => false)

/-- The table contains every binary successor of a staged tree. -/
theorem Staged.supported (h : Staged (offered menu) b q F u)
    (cover : ∀ H ∈ table menu q F, H ∈ U) :
    Supported (fun H i => allow U H i = true) F u := by
  induction q generalizing F u with
  | zero =>
    obtain ⟨v, rfl⟩ := h
    exact True.intro
  | succ q ih =>
    rcases h with ⟨v, rfl⟩ | ⟨S, mem, _, read⟩
    · exact True.intro
    apply read.supported
    · intro A sub w
      exact cover _ (table_child mem sub w _ (table_self menu q _))
    intro x v next
    exact ih next (fun H hH => cover _ (table_child mem (Subset.refl S) x H hH))

theorem Staged.on_table (h : Staged (offered menu) b q blank u) :
    Supported (fun H i => allow (faces (table menu q blank)) H i = true) blank u :=
  h.supported (fun _ mem => mem_faces.mpr (Or.inr mem))

/-- Solve for an arbitrary target with a known leaf bound. The learner
can use a different leaf budget for its output. -/
theorem learn_batches (reg : Regular W σ) (raw : DT I) (size : raw.leaves ≤ s)
    (uses : Uses B G) (rate : 0 ≤ θ) (width : ∀ j, (B j).card ≤ b)
    (select : Selects (offered menu) Good raw.run B θ) (root : Good blank)
    (t : DT J) (dep : depth t ≤ q) (same : ∀ x, t.run (fun j => G j x) = raw.run x) :
    let o := learn (table menu q blank) W (q*b) (2^(q*b)) raw.run
    Fresh o blank ∧ depth o ≤ q*b ∧ o.leaves ≤ 2^(q*b) ∧
      dist raw.run o.run ≤ q * (b * θ / 2) + 2 * (s * σ) := by
  obtain ⟨v, staged, fr, short, cap, err⟩ := exact_compare uses rate width select root t dep same
  exact approximate reg raw size v fr short cap staged.on_table err

theorem cached_batches (reg : Regular W σ) (raw : DT I) (up : Monotone raw.run)
    (size : raw.leaves ≤ s) (uses : Uses B G) (rate : 0 ≤ θ)
    (width : ∀ j, (B j).card ≤ b)
    (select : Selects (offered menu) Good raw.run B θ) (root : Good blank)
    (t : DT J) (dep : depth t ≤ q) (same : ∀ x, t.run (fun j => G j x) = raw.run x)
    (earlier : List (Input I)) :
    let out := cached (table menu q blank) W (q*b) (2^(q*b)) earlier raw.run
    Fresh out.1 blank ∧ depth out.1 ≤ q*b ∧ out.1.leaves ≤ 2^(q*b) ∧
      dist raw.run out.1.run ≤ q * (b * θ / 2) + 2 * (s * σ) ∧
      out.2.length ≤ (Fintype.card I + 1) * s := by
  obtain ⟨v, staged, fr, short, cap, err⟩ := exact_compare uses rate width select root t dep same
  exact cached_approximate reg raw up size v fr short cap staged.on_table err earlier

/-- Counts for the optimizer itself, separate from generating the menu.
The first bound also holds without the monotonicity promise. -/
theorem fit_counts (lists : ∀ A, (menu A).length ≤ m)
    (width : ∀ A, ∀ R ∈ menu A, R.card ≤ b) (q : ℕ) (W : Fin n → Input I)
    (f : Input I → Bool) :
    let L := table menu q blank
    let data := answers (questions L W) f
    (questions L W).length ≤ ((m * 3^b + 1)^q + 1) * n ∧
    entries (faces L) (cost W data) (q*b) (2^(q*b)) ≤ ((m * 3^b + 1)^q + 1) * 2^(q*b) := by
  let L := table menu q blank
  have few := (faces_le L).trans (Nat.succ_le_succ (table_length lists width q blank))
  exact ⟨(questions_bound L W).trans (Nat.mul_le_mul_right _ few),
    (entries_bound (root_mem L) _ _ _).trans (Nat.mul_le_mul_right _ few)⟩

end Direct.Section.Skip
