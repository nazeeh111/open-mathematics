import Direct.SectionDepthLeaves

/-!
# A depth bound from one common setting of the shared bits

For a leaf budget `s` and rank floor `k ≥ 2`, the logical depth is at most
`Nat.log 2 s / (k - 1)`. The logarithm and division both round down.
The rule and its gates need not be increasing. The baseline only serves
to prove existence of a short logical tree. The expanded tree computes
the original target on every input.
-/

open UniformBarrier
namespace Direct.Section.Depth
open Repetition.Cut

variable {I X : Type} [DecidableEq I] [Fintype X]
    {F : Input I → Bool} {G : I → Input X → Bool} {B : I → Finset X} {k s b : ℕ}

/-- Composition on independent blocks, with arbitrary interleavings and
repeated tests in the original tree. -/
theorem disjoint (hk : 2 ≤ k) (ranks : ∀ i, RankAtLeast (G i) k)
    (raw : DT (I × X)) (size : raw.leaves ≤ s)
    (computes : ∀ z, raw.run z = F fun i => G i fun j => z (i,j)) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ depth t ≤ Nat.log 2 s / (k - 1) := by
  obtain ⟨t, fr, exactness, charge⟩ :=
    disjoint_charge (by omega : 1 ≤ k) ranks raw size computes
  exact ⟨t, fr, exactness, (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr
    (charge.trans (Nat.sub_le ..))⟩

/-- With unequal ranks, each path pays the sum of the individual costs. -/
theorem baseline_weighted {w : I → ℕ} (support : Supported B G) (base : Input X)
    (ranks : ∀ i, RankAtLeast (residual B G base i) (w i + 1))
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ pathCost w t ≤ Nat.log 2 s - 1 := by
  obtain ⟨u, small, correct⟩ := fix_shared support base raw computes
  exact disjoint_weighted ranks u (small.trans size) correct

/-- After the shared inputs have been fixed once, only exclusive positions
remain in each gate. The resulting bound holds for the whole logical rule. -/
theorem baseline (support : Supported B G) (base : Input X) (hk : 2 ≤ k)
    (ranks : ∀ i, RankAtLeast (residual B G base i) k)
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ depth t ≤ Nat.log 2 s / (k - 1) := by
  obtain ⟨u, small, correct⟩ := fix_shared support base raw computes
  exact disjoint hk ranks u (small.trans size) correct

/-- An alternative premise uses the minimum exact leaf count of each
residual gate. The integer inequality specifies how much each
logical question costs at a given exponential rate `1/d`. -/
theorem baseline_rate {d u r : ℕ} (support : Supported B G)
    (width : ∀ i, (B i).card ≤ b) (base : Input X)
    (scale : 4*d ≤ 2^u) (pos : 1 ≤ r) (small : u*r*(2*d) < b)
    (hard : ∀ i, ∀ t : DT X, t.run = residual B G base i → 2^b ≤ t.leaves^d)
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ t : DT I, Fresh t blank ∧ t.run = F ∧ depth t ≤ Nat.log 2 s / r := by
  have ranks (i : I) : RankAtLeast (residual B G base i) (r+1) :=
    rank_of_rate (residual_support B G base i) (width i) scale small (hard i)
  exact baseline support base (Nat.succ_le_succ pos) ranks raw size computes

omit [DecidableEq I] in
/-- Read whole gates on the original cube. The overlaps are unrestricted
and no input position needs to be read twice along a path. -/
theorem raw_depth [DecidableEq X] (support : Supported B G)
    (width : ∀ i, (B i).card ≤ b) (base : Input X) (hk : 2 ≤ k)
    (ranks : ∀ i, RankAtLeast (residual B G base i) k)
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ u : DT X, Fresh u blank ∧ u.run = raw.run ∧ depth u ≤ (Nat.log 2 s / (k - 1)) * b := by
  classical
  obtain ⟨t, _, correct, short⟩ := baseline support base hk ranks raw size computes
  obtain ⟨u, fr, eq, cost⟩ := read_gates support width t
  refine ⟨u, fr, ?_, cost.trans (Nat.mul_le_mul_right _ short)⟩
  funext x
  rw [eq, correct, computes]

omit [DecidableEq I] in
/-- The widths can vary arbitrarily if each one is at most a common
multiple of the cost of querying that slot. -/
theorem raw_scaled [DecidableEq X] {w : I → ℕ} {c : ℕ} (support : Supported B G)
    (width : ∀ i, (B i).card ≤ c * w i) (base : Input X)
    (ranks : ∀ i, RankAtLeast (residual B G base i) (w i + 1))
    (raw : DT X) (size : raw.leaves ≤ s) (computes : ∀ x, raw.run x = F fun i => G i x) :
    ∃ u : DT X, Fresh u blank ∧ u.run = raw.run ∧ depth u ≤ c * (Nat.log 2 s - 1) := by
  classical
  obtain ⟨t, _, correct, short⟩ := baseline_weighted support base ranks raw size computes
  obtain ⟨u, fr, eq, cost⟩ := read_weighted support (w := fun i => c * w i) width t
  rw [pathCost_scale] at cost
  refine ⟨u, fr, ?_, cost.trans (Nat.mul_le_mul_left _ short)⟩
  funext x
  rw [eq, correct, computes]

end Direct.Section.Depth
