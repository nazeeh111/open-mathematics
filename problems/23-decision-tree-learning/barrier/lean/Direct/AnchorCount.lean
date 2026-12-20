import Direct.AnchorSum

/-! Expected number of nonzero shifted coefficients through any degree. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Anchor
set_option maxHeartbeats 1100000

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]

def small (d : ℕ) (f : Map I K) :=
  univ.filter fun U : Finset I => U.card ≤ d ∧ cf f U ≠ 0

def pairs (K : Type) [Field K] (p : Pattern I) (d : ℕ) (U : Finset I) :=
  univ.filter fun a : Input I => U ∈ small d (term K p a)

theorem slice_count (K : Type) [Field K] (p : Pattern I) (d : ℕ) {U : Finset I}
    (hu : U ⊆ p.1) :
    (pairs K p d U).card * 2^p.1.card ≤ trials I * 2^d := by
  obtain h|⟨a,ha⟩ := (pairs K p d U).eq_empty_or_nonempty
  · simp [h]
  have hs : pairs K p d U ⊆ box (p.1 \ U) p.2 := by
    intro y hy
    apply mem_filter.mpr
    exact ⟨mem_univ _,(term_location (mem_filter.mp (mem_filter.mp hy).2).2.2).2⟩
  have hsize : U.card ≤ d := (mem_filter.mp (mem_filter.mp ha).2).2.1
  have e : (2:ℕ)^p.1.card = 2^(p.1 \ U).card * 2^U.card := by
    rw [← pow_add,card_sdiff_add_card_eq_card hu]
  rw [e,← mul_assoc]
  have hle := Nat.mul_le_mul_right (2^(p.1 \ U).card) (card_le_card hs)
  rw [box_size] at hle
  exact Nat.mul_le_mul hle (Nat.pow_le_pow_right (by decide) hsize)

theorem path_sum (K : Type) [Field K] (p : Pattern I) (d : ℕ) :
    ∑ a : Input I, (small d (term K p a)).card ≤ trials I * 2^d := by
  have eq : ∀ a : Input I, (small d (term K p a)).card =
      ∑ U ∈ p.1.powerset, if U ∈ small d (term K p a) then (1 : ℕ) else 0 := by
    intro a
    have sub : small d (term K p a) ⊆ p.1.powerset := by
      intro U hu
      exact mem_powerset.mpr (term_location (mem_filter.mp hu).2.2).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    simp
  simp_rw [eq]
  rw [sum_comm]
  have one (U : Finset I) :
      ∑ a : Input I, (if U ∈ small d (term K p a) then (1:ℕ) else 0) =
        (pairs K p d U).card := (card_filter _ _).symm
  simp_rw [one]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^p.1.card by positivity)
  rw [sum_mul]
  apply le_trans (b := ∑ _U ∈ p.1.powerset, trials I * 2^d)
  · exact sum_le_sum fun _ h => slice_count K p d (mem_powerset.mp h)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_powerset,mul_comm]

theorem sparse (K : Type) [Field K] (t : UniformBarrier.Tree I) (d : ℕ) :
    ∑ a : Input I, (small d (lifted K t a)).card ≤ t.leaves * (trials I * 2^d) := by
  have one (a : Input I) : (small d (lifted K t a)).card ≤
      ∑ p ∈ activePaths t, (small d (term K p a)).card := by
    have sub : small d (lifted K t a) ⊆
        (activePaths t).biUnion (fun p => small d (term K p a)) := by
      intro U hu
      obtain ⟨_,hd,hc⟩ := mem_filter.mp hu
      rw [coeff] at hc
      obtain ⟨p,hp,nz⟩ := exists_ne_zero_of_sum_ne_zero hc
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hd,nz⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  apply (sum_le_sum (fun a _ => one a)).trans
  rw [sum_comm]
  apply le_trans (b := ∑ _p ∈ activePaths t, trials I * 2^d)
  · exact sum_le_sum fun p _ => path_sum K p d
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (path_bound t))

end Direct.Anchor
