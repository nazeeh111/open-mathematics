import Direct.OverlapProducts

/-! Tracking a path by the sum of the sizes of the blocks already read.
This allows the next block to have any size within the remaining budget. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {I : Type} [DecidableEq I] {f : Fn I} {A S B : Finset I}
  {x y : Input I} {d b m : ℕ}

theorem delta_fixed (f : Fn I) (x : Input I) (sep : Disjoint B S) :
    delta B (pin S x f) = pin S x (delta B f) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have side : i ∉ S := fun e => disjoint_left.mp sep (mem_insert_self _ _) e
    have e := ih (Disjoint.mono_left (subset_insert _ _) sep)
    rw [dstep _ hi,dstep f hi,e]
    funext y
    have same : fixBits S x (turn i y) = turn i (fixBits S x y) := by
      funext j
      by_cases ne : j = i
      · subst j
        simp [fixBits,turn,side]
      simp [fixBits,turn,ne]
    simp only [diff,pin,same]

variable [Fintype I]

theorem touches_free (v : Input I) (hit : ∀ y, delta B (pin S v f) y = true) :
    Disjoint B S := by
  have uses : Uses univ f := by
    intro a b e
    rw [show a = b from funext fun i => e i (mem_univ _)]
  have sub := supported (uses.fix S v) (hit v)
  exact disjoint_left.mpr fun _ i => (mem_sdiff.mp (sub i)).2

theorem full_block {z : Tape I d} (f : Fn I) (k : ℕ) (small : Low k f)
    (test : Honest z (family f k)) :
    (grow z f k = ∅ ∧ Flat f) ∨
    ((grow z f k).Nonempty ∧ ∀ x, delta (grow z f k) f x = true) := by
  induction k generalizing f with
  | zero => exact Or.inl ⟨rfl,small⟩
  | succ k ih =>
    rw [grow]
    split
    next h =>
      have hit : noticed z (diff f h.choose) := (mem_filter.mp h.choose_spec).2
      have sub : Honest z (family (diff f h.choose) k) :=
        fun g hg => test g (family_step f k h.choose hg)
      refine Or.inr ⟨insert_nonempty _ _,fun x => ?_⟩
      have live : delta (grow z (diff f h.choose) k) (diff f h.choose) x = true := by
        rcases ih _ (small h.choose) sub with ⟨e,flat⟩|⟨_,v⟩
        · obtain ⟨j,hj⟩ := hit
          rw [e,dnil]
          exact (flat x (z j)).trans hj
        exact v x
      have a : h.choose ∉ grow z (diff f h.choose) k := by
        intro mem
        rw [duplicate mem] at live
        contradiction
      rw [dfirst f a]
      exact live
    next h =>
      refine Or.inl ⟨rfl,edges ?_⟩
      intro i x
      by_contra! ne
      have nz : diff f i x = true := by simpa using ne
      have hit := test _ (family_step f k i (family_self _ _)) ⟨x,nz⟩
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hit⟩⟩

/-- Cumulative bound for any disjoint family at one common input. -/
def Capacity (m : ℕ) (f : Fn I) : Prop :=
  ∀ (x : Input I) (T : Finset (Finset I)), (T : Set (Finset I)).Pairwise Disjoint →
    (∀ B ∈ T, delta B f x = true) → (∑ B ∈ T, B.card) ≤ m

/-- History records only the blocks, fixed coordinates, and their answers.
A recorded difference remains one at every completion. -/
structure History (m b : ℕ) (f : Fn I) (S : Finset I) (v : Input I)
    (T : Finset (Finset I)) : Prop where
  dis : (T : Set (Finset I)).Pairwise Disjoint
  sub : ∀ A ∈ T, A ⊆ S
  live : ∀ x, Agrees S x v → ∀ A ∈ T, delta A f x = true
  size : (∑ A ∈ T, A.card) + b = m

variable {T : Finset (Finset I)} {v : Input I}

omit [Fintype I] in
theorem start (f : Fn I) (m : ℕ) (v : Input I) : History m m f ∅ v ∅ :=
  ⟨by simp,by simp,by simp,by simp⟩

theorem History.more (hist : History m b f S v T) (lim : Capacity m f)
    (ne : B.Nonempty) (hit : ∀ y, delta B (pin S v f) y = true) :
    B.card ≤ b ∧ ∀ y,
      History m (b-B.card) f (S ∪ B) (fixBits S v y) (insert B T) := by
  have sep := touches_free v hit
  have dis : (↑(insert B T) : Set (Finset I)).Pairwise Disjoint := by
    intro A ha C hc diff
    change A ∈ insert B T at ha
    change C ∈ insert B T at hc
    rcases mem_insert.mp ha with rfl|ma
    · rcases mem_insert.mp hc with rfl|mc
      · exact (diff rfl).elim
      exact Disjoint.mono_right (hist.sub _ mc) sep
    rcases mem_insert.mp hc with rfl|mc
    · exact (Disjoint.mono_right (hist.sub _ ma) sep).symm
    exact hist.dis ma mc diff
  have fresh : B ∉ T := by
    obtain ⟨i,hi⟩ := ne
    exact fun mem => disjoint_left.mp sep hi (hist.sub _ mem hi)
  have live : ∀ x, Agrees S x v → ∀ A ∈ insert B T, delta A f x = true := by
    intro x hx A ha
    rcases mem_insert.mp ha with rfl|ma
    · have same : fixBits S v x = x := by
        funext i
        by_cases hi : i ∈ S
        · simp [fixBits,hi,hx i hi]
        simp [fixBits,hi]
      have yes := hit x
      rw [delta_fixed _ _ sep,pin,same] at yes
      exact yes
    exact hist.live x hx A ma
  have fee := lim v (insert B T) dis (live v (fun _ _ => rfl))
  rw [sum_insert fresh] at fee
  have base := hist.size
  refine ⟨by omega,fun y => ⟨dis,?_,?_,?_⟩⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl|ma
    · exact subset_union_right
    exact (hist.sub _ ma).trans subset_union_left
  · intro x hx
    exact live x (fun i hi => (hx i (mem_union_left _ hi)).trans (if_pos hi))
  · rw [sum_insert fresh]
    omega

end Direct.Overlap
