import Direct.SectionSkipStep

/-!
# Approximation by real batches with virtual answers

Each logical question reads a group. On the actual face choose any
available batch in that group that includes the free positions of high
actual influence and preserves the chosen face invariant. All additional
answers needed in the simulation are supplied virtually. Even when the
groups overlap, q logical questions of width at most b cost at most
q times b times the influence threshold divided by two in extra error.
-/

open Finset UniformBarrier
noncomputable section
namespace Direct.Section.Skip
open Repetition.Cut Repetition.Prune

variable {I J : Type} [DecidableEq I] [Fintype I] {B : J → Finset I}
    {G : J → Input I → Bool} {f : Input I → Bool} {F : Face I}
    {allowed : Face I → Finset I → Prop} {Good : Face I → Prop}
    {θ : ℚ} {q b : ℕ}

/-- A local condition on real faces. It makes no reference to the
simulated prediction, the virtual record, or the logical tree. -/
def Selects (allowed : Face I → Finset I → Prop) (Good : Face I → Prop)
    (f : Input I → Bool) (B : J → Finset I) (θ : ℚ) : Prop :=
  ∀ F, Good F → ∀ j, ∃ R, allowed F R ∧ R ⊆ B j ∧ (∀ i ∈ R, F i = none) ∧
    (∀ i ∈ B j, F i = none → i ∉ R → influence f F i ≤ θ) ∧
    ∀ w, Good (assign F R w)

/-- The comparison works from an arbitrary state. Earlier simulation
errors do not acquire any multiplier, even when V contradicts F. -/
theorem simulate_bound (uses : Uses B G) (rate : 0 ≤ θ) (width : ∀ j, (B j).card ≤ b)
    (select : Selects allowed Good f B θ) (t : DT J) (dep : depth t ≤ q)
    (good : Good F) (V : Face I) :
    ∃ u, Staged allowed b q F u ∧
      error f F u ≤ loss f F (simulate G t V) + q * (b * θ / 2) := by
  induction t generalizing q F V with
  | leaf v =>
    refine ⟨.leaf v, Staged.leaf _, ?_⟩
    exact le_add_of_nonneg_right (by positivity)
  | ask j l r il ir =>
    cases q with
    | zero => simp [depth] at dep
    | succ q =>
      rw [depth] at dep
      obtain ⟨dl, dr⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ dep)
      obtain ⟨R, list, sub, free, low, next⟩ := select F good j
      obtain ⟨word, _, cost, resolve⟩ := step uses f V l r rate (width j) low
      let W := assign V (skipped F V (B j) R) word
      let T := simulate G (.ask j l r) W
      have children (x : Input I) : ∃ u, Staged allowed b q (assign F R x) u ∧
          error f (assign F R x) u ≤ loss f (assign F R x) T + q * (b * θ / 2) := by
        obtain ⟨v, eq⟩ := resolve x
        unfold loss T
        rw [eq]
        cases v
        · exact il dl (next x) W
        · exact ir dr (next x) W
      obtain ⟨u, read, err⟩ := assemble f T _ free children
      have small := (card_le_card sub).trans (width j)
      refine ⟨u, Or.inr ⟨R, list, small, read⟩, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [err, cost]

/-- The result compares against any logical tree. The target need
not agree with the logical prediction. -/
theorem compare (uses : Uses B G) (rate : 0 ≤ θ) (width : ∀ j, (B j).card ≤ b)
    (select : Selects allowed Good f B θ) (root : Good blank)
    (t : DT J) (dep : depth t ≤ q) :
    ∃ u, Staged allowed b q blank u ∧ Fresh u blank ∧ depth u ≤ q*b ∧
      u.leaves ≤ 2^(q*b) ∧
      dist f u.run ≤ dist f (fun x => t.run (fun j => G j x)) + q * (b * θ / 2) := by
  obtain ⟨u, staged, err⟩ := simulate_bound uses rate width select t dep root blank
  exact ⟨u, staged, staged.bounds.1, staged.bounds.2, staged.size, err⟩

/-- With an exact logical tree the only error is the charge for skipped
positions. Neither freshness of the logical tree nor monotonicity is needed. -/
theorem exact_compare (uses : Uses B G) (rate : 0 ≤ θ) (width : ∀ j, (B j).card ≤ b)
    (select : Selects allowed Good f B θ) (root : Good blank)
    (t : DT J) (dep : depth t ≤ q) (same : ∀ x, t.run (fun j => G j x) = f x) :
    ∃ u, Staged allowed b q blank u ∧ Fresh u blank ∧ depth u ≤ q*b ∧
      u.leaves ≤ 2^(q*b) ∧ dist f u.run ≤ q * (b * θ / 2) := by
  obtain ⟨u, staged, fr, short, size, err⟩ := compare uses rate width select root t dep
  rw [funext same, dist_self, zero_add] at err
  exact ⟨u, staged, fr, short, size, err⟩

/-- Select all free high-influence positions and optionally retain
additional free positions specified by an arbitrary policy. -/
def retain (f : Input I → Bool) (θ : ℚ) (B : J → Finset I)
    (extra : Face I → J → Finset I) (F : Face I) (j : J) : Finset I :=
  (B j).filter fun i => F i = none ∧ (θ ≤ influence f F i ∨ i ∈ extra F j)

theorem retain_selects (f : Input I → Bool) (θ : ℚ) (B : J → Finset I)
    (extra : Face I → J → Finset I) :
    Selects (fun F R => ∃ j, R = retain f θ B extra F j) (fun _ => True) f B θ := by
  intro F _ j
  refine ⟨_, ⟨j, rfl⟩, filter_subset _ _, fun _ h => (mem_filter.mp h).2.1,
    ?_, fun _ => True.intro⟩
  intro i hi free miss
  exact le_of_not_ge fun high => miss (mem_filter.mpr ⟨hi, free, Or.inl high⟩)

/-- Unconditional choice of real batches given the gates and logical
tree. Set extra to the empty set for just the high-influence positions. -/
theorem high_witness (uses : Uses B G) (rate : 0 ≤ θ) (width : ∀ j, (B j).card ≤ b)
    (extra : Face I → J → Finset I) (t : DT J) (dep : depth t ≤ q)
    (same : ∀ x, t.run (fun j => G j x) = f x) :
    ∃ u, Staged (fun F R => ∃ j, R = retain f θ B extra F j) b q blank u ∧
      Fresh u blank ∧ depth u ≤ q*b ∧ u.leaves ≤ 2^(q*b) ∧
      dist f u.run ≤ q * (b * θ / 2) :=
  exact_compare uses rate width (retain_selects f θ B extra) True.intro t dep same

end Direct.Section.Skip
