import Direct.ExplainDelta

/-! Recovering an inclusion-maximal raw coefficient by difference tests. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1400000

variable {I J K : Type} [Field K]

/-- S is contained in a nonzero raw monomial. -/
def live (p : Finset I → Finset J → K) (S : Finset I) :=
  ∃ U, S ⊆ U ∧ ∃ Z, raw p U Z ≠ 0

variable [DecidableEq I] {S : Finset I} {p : Finset I → Finset J → K}

theorem detected {X Z} (nz : delta S (fun A => p A Z) X ≠ 0) :
    live p S := by
  by_contra! none
  have zero (U : Finset I) (sub : S ⊆ U) : raw p U Z = 0 := by
    by_contra ne
    exact none ⟨U,sub,Z,ne⟩
  have ds : Disjoint S (X \ S) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  exact nz ((shift (fun A => p A Z) _ ds (fun T lt => zero T lt.1)).trans (zero _ Subset.rfl))

variable [Fintype I] [DecidableEq J] [Fintype J] {t : ℕ}

theorem live.enlarge (ok : live p S) (low : totalBelow t p) :
    ∃ U T, S ⊆ U ∧ Top p U T ∧ U.card + T.card < t := by
  let L := univ.filter (fun U => S ⊆ U ∧ ∃ z, raw p U z ≠ 0)
  obtain ⟨A,sub,ha⟩ := ok
  have ne : L.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,sub,ha⟩⟩
  obtain ⟨U,mU,large⟩ := exists_max_image L card ne
  obtain ⟨su,ha⟩ := (mem_filter.mp mU).2
  obtain ⟨T,hT⟩ := choose_monomial (raw p U) ha
  refine ⟨U,T,su,⟨hT,?_⟩,lt_of_not_ge (fun h => hT.1 (low U T h))⟩
  intro V strict z
  by_contra nz
  exact not_le_of_gt (card_lt_card strict) (large V
    (mem_filter.mpr ⟨mem_univ _,su.trans strict.1,z,nz⟩))

/-- If the scan has no false negatives and stops, its support is
maximal. We only need to exhibit one maximal coefficient of the mask. -/
theorem live.terminal (ok : live p S) (low : totalBelow t p)
    (stop : ∀ i ∉ S, ¬live p (insert i S)) :
    ∃ T, Top p S T ∧ S.card + T.card < t := by
  obtain ⟨U,T,sub,top,h⟩ := ok.enlarge low
  have eq : S = U := by
    apply Subset.antisymm sub
    intro i hi
    by_contra miss
    have nz : ∃ Z, raw p U Z ≠ 0 := by
      by_contra! z
      exact top.nonzero.1 (sum_eq_zero fun Z _ => by simp only [z,mul_zero])
    exact stop i miss ⟨U,insert_subset hi sub,nz⟩
  exact ⟨T,eq.symm ▸ top,by rw [eq]; exact h⟩

end Direct.Explain
