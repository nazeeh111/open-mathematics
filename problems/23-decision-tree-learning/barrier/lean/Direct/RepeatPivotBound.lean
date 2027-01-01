import Direct.RepeatPivotCache
import Direct.RepeatPivotInfluence

/-!
# A leaf bound for the poor-prefix estimate

Minimal signed forcing rows have distinct leaves at their most unfavorable
completions. This bounds the size of each cache, while total influence is
bounded by any integer D with at most 2^D leaves.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Pivot

variable {I J V : Type} [DecidableEq I] {f : Input I → Bool} {b : Bool} {T : Finset I}

def worst (b : Bool) (T : Finset I) : Input I := fun i => if i ∈ T then b else !b

def forces (f : Input I → Bool) (b : Bool) (T : Finset I) :=
  ∀ y, Agrees T y (fun _ => b) → f y = b

def PrimeRow (f : Input I → Bool) (b : Bool) (T : Finset I) :=
  forces f b T ∧ ∀ U ⊂ T, ¬ forces f b U

theorem worst_forces (up : Monotone f) (hit : f (worst b T) = b) : forces f b T := by
  intro y hy
  cases b
  · have le : y ≤ worst false T := by
      intro j
      by_cases hj : j ∈ T
      · simp [worst,hj,hy j hj]
      simp [worst,hj]
    have u := up le
    rw [hit] at u
    exact le_antisymm u (by simp)
  have le : worst true T ≤ y := by
    intro j
    by_cases hj : j ∈ T
    · simp [worst,hj,hy j hj]
    simp [worst,hj]
  have u := up le
  rw [hit] at u
  exact le_antisymm (by simp) u

/-- Two rows reaching the same leaf have an intersection reaching that
leaf as well. We count recursively without assigning leaf addresses. -/
theorem separated_count (t : UniformBarrier.Tree I) (b : Bool) (R : Finset (Finset I))
    (sep : ∀ N ∈ R, ∀ P ∈ R, t.run (worst b (N ∩ P)) = b ↔ N = P) :
    R.card ≤ t.leaves := by
  induction t generalizing R with
  | leaf c =>
    rw [UniformBarrier.Tree.leaves]
    exact card_le_one.mpr fun N hn P hp => (sep N hn P hp).mp ((sep N hn N hn).mpr rfl)
  | ask i l r il ir =>
    let side (a : Bool) := R.filter fun T => worst b T i = a
    have branch (a : Bool) : ∀ N ∈ side a, ∀ P ∈ side a,
        (if a then r else l).run (worst b (N ∩ P)) = b ↔ N = P := by
      intro N hn P hp
      obtain ⟨nr,nv⟩ := mem_filter.mp hn
      obtain ⟨pr,pv⟩ := mem_filter.mp hp
      have same : worst b (N ∩ P) i = a := by
        by_cases inside : i ∈ N
        · simpa [worst,inside] using pv
        simpa [worst,inside] using nv
      cases a <;> simpa [UniformBarrier.Tree.run,same] using sep N nr P pr
    have split : (side false).card + (side true).card = R.card := by
      simpa [side] using filter_card_add_filter_neg_card_eq_card (s := R)
        (fun T => worst b T i = false)
    rw [← split,UniformBarrier.Tree.leaves]
    exact Nat.add_le_add (il _ (branch false)) (ir _ (branch true))

theorem prime_count (t : UniformBarrier.Tree I) (up : Monotone t.run)
    {R : Finset (Finset I)} (prime : ∀ T ∈ R, PrimeRow t.run b T) :
    R.card ≤ t.leaves := by
  apply separated_count t b R
  intro N hn P hp
  constructor
  · intro hit
    have same (U : Finset I) (hu : U ∈ R) (sub : N ∩ P ⊆ U) : N ∩ P = U := by
      by_contra ne
      exact (prime U hu).2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (worst_forces up hit)
    exact (same N hn inter_subset_left).symm.trans (same P hp inter_subset_right)
  rintro rfl
  rw [inter_self]
  exact (prime N hn).1 _ (fun i hi => by simp [worst,hi])

variable [Fintype I] [Fintype J]

/-- Poor vertices in a tree of at most s leaves. After division by the
cube and sample sizes, and by the two powers on the left, the three costs
are the read bound times D divided by 2^(m+1), the discrepancy term,
and at most 2s² times (2^(-k) plus the cylinder error). -/
theorem poor_bound {Q : J → Input I} {R : Bool → Finset (Finset I)}
    {k m D r s e : ℕ} (acc : Accurate Q e)
    (t : UniformBarrier.Tree I) (up : Monotone t.run)
    (cache : Cache Q R t.run) (prime : ∀ b T, T ∈ R b → PrimeRow t.run b T)
    (size : t.leaves ≤ s) (scale : s ≤ 2^D)
    {U : Finset V} {bit : V → I} {path : V → Finset I} {value : V → Input I}
    (nodes : U.card ≤ s) (short : ∀ v ∈ U, (path v).card ≤ D)
    (poor : ∀ v ∈ U, Poor (groups R k) (path v) (bit v) m)
    (read : ∀ i, (U.filter fun v => bit v = i).card ≤ r)
    (apart : ∀ v ∈ U, ∀ w ∈ U, bit v = bit w → v ≠ w →
      Disjoint (face (path v) (value v)) (face (path w) (value w))) :
    (∑ v ∈ U, (face (path v) (value v) ∩ pivots t.run (bit v)).card) *
        Fintype.card J * 2^(m+1) * 2^k ≤
      (r * (Fintype.card (Input I) * D) * Fintype.card J +
        s * ((2^D + 2^(m+1)) * (s^2*e))) * 2^k +
      s * ((s+s) * (Fintype.card (Input I) * Fintype.card J + e * 2^k)) * 2^(m+1) := by
  have count (b : Bool) := (prime_count t up (prime b)).trans size
  have influence := total_influence t (size.trans scale)
  have square : t.leaves^2 ≤ s^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_le_mul size size
  refine (cached_poor_sum acc t cache short poor read apart).trans ?_
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add ?_ ?_))
    (Nat.mul_le_mul_right _ ?_)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ influence)
  · exact Nat.mul_le_mul nodes (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ square))
  exact Nat.mul_le_mul (card_image_le.trans nodes)
    (Nat.mul_le_mul_right _ (Nat.add_le_add (count false) (count true)))

end Direct.Repetition.Pivot
