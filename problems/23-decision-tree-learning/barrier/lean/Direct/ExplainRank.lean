import Direct.ExplainScan

/-! Tracking raw degree along a sequence of successful differences. -/

open Finset Direct.Band
open scoped Classical
noncomputable section
namespace Direct.Explain
set_option maxHeartbeats 1100000

namespace Walk

variable {I J K : Type} [Fintype I] [Field K]
  {p : Finset I → Finset J → K} {S U : Finset I} {d : ℕ}

def pool (p : Finset I → Finset J → K) (S : Finset I) :=
  univ.filter fun U => S ⊆ U ∧ ∃ Z, raw p U Z ≠ 0

/-- The largest remaining raw degree. Used only for analysis. -/
def left (p : Finset I → Finset J → K) (S : Finset I) :=
  (pool p S).sup card - S.card

theorem mem_pool : U ∈ pool p S ↔ S ⊆ U ∧ ∃ Z, raw p U Z ≠ 0 := by simp [pool]

theorem left_size (ok : live p S) :
    S.card ≤ (pool p S).sup card := by
  obtain ⟨U,sub,nz⟩ := ok
  exact (card_le_card sub).trans (le_sup (mem_filter.mpr ⟨mem_univ _,sub,nz⟩ :
    U ∈ pool p S))

theorem left_lt (sub : S ⊂ U) (next : live p U) : left p U < left p S := by
  have sm : pool p U ⊆ pool p S := by
    intro V hv
    obtain ⟨h,a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,sub.1.trans a,b⟩
  have le : (pool p U).sup card ≤ (pool p S).sup card := Finset.sup_mono sm
  have := left_size next
  have := card_lt_card sub
  unfold left
  omega

theorem left_initial (p : Finset I → Finset J → K) (S : Finset I) :
    left p S ≤ Fintype.card I :=
  (Nat.sub_le _ _).trans (Finset.sup_le (fun i _ => card_le_univ i))

theorem done (ok : live p S) (z : left p S = 0) :
    (∃ Z, raw p S Z ≠ 0) ∧ ∀ U, S ⊂ U → ∀ Z, raw p U Z = 0 := by
  have all (V : Finset I) (sub : S ⊆ V) (ne : ∃ Z, raw p V Z ≠ 0) : V = S := by
    have le : V.card ≤ (pool p S).sup card :=
      le_sup (mem_filter.mpr ⟨mem_univ _,sub,ne⟩)
    unfold left at z
    exact (eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨A,sub,nz⟩ := ok
  refine ⟨(all A sub nz) ▸ nz,fun U h Z => ?_⟩
  by_contra ne
  exact h.2 (by rw [all U h.1 ⟨Z,ne⟩])

variable [Fintype J] [DecidableEq J]

theorem highest (ok : live p S) (low : totalBelow (d+1) p) :
    ∃ U T, S ⊆ U ∧ Top p U T ∧ U.card = S.card + left p S ∧ U.card + T.card ≤ d := by
  obtain ⟨A,sub,ne⟩ := ok
  have mem : A ∈ pool p S := mem_pool.mpr ⟨sub,ne⟩
  obtain ⟨U,hU,large⟩ := exists_mem_eq_sup _ ⟨A,mem⟩ card
  obtain ⟨su,nz⟩ := mem_pool.mp hU
  obtain ⟨T,hT⟩ := choose_monomial (raw p U) nz
  have e : U.card = S.card + left p S := by
    unfold left
    rw [large]
    have := card_le_card su
    omega
  refine ⟨U,T,su,⟨hT,?_⟩,e,le_of_not_gt (fun he => hT.1 (low U T he))⟩
  intro V lt Z
  refine Classical.byContradiction fun liveV => ?_
  have hV : V ∈ pool p S :=
    mem_pool.mpr ⟨su.trans lt.1,Z,liveV⟩
  exact (not_le_of_gt (card_lt_card lt)) ((le_sup (f := card) hV).trans_eq large)

theorem left_bound (ok : live p S) (low : totalBelow (d+1) p) :
    S.card + left p S ≤ d := by
  obtain ⟨_,_,_,_,e,le⟩ := highest ok low
  omega

end Walk

end Direct.Explain
