import Direct.FlowRoute

/-! All short primes are retained. Filtering the retained patterns gives
exactly the original branching catalogue, with a different bound on work. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] [Fintype I] {a t : ℕ} {f : Fn I}
  {p z : Pattern I} {P T : Finset I} {x : Input I}

theorem internally (deg : Low a f) (pr : Prime f P x)
    (mem : p ∈ cone P x) (ne : p ≠ record P x) :
    1 ≤ ∑ z ∈ cone P x, send a f p z := by
  obtain ⟨T,sub,rfl⟩ := (below _ _ _).mp mem
  let v : Pattern I → ℝ := fun z => if z ∈ cone P x then 1 else 0
  have e : (∑ z ∈ cone P x, send a f (record T x) z) =
      (router a f (record T x)).eval (fun U y => v (advance (record T x) U y)) := by
    rw [← send_sum]
    simp only [v,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [e]
  obtain ⟨safe,_,ok⟩ := router_spec deg (record T x)
  have down := down_many pr sub (fun i hi => (agree_trim T x i hi).symm)
  refine le_trans (ok (not_flat pr sub ne) (P \ T) x down.1) (safe _ _ ?_)
  intro U y _
  unfold reward
  by_cases part : agrees (P \ T) x U y
  · rw [if_pos part]
    exact (if_pos (grow_in sub part)).ge
  rw [if_neg part]
  unfold v
  split <;> simp

theorem survive (deg : Low a f) (pr : Prime f P x) (size : P.card ≤ t) :
    (plan deg).kept t (record P x) := by
  refine (plan deg).reach t (C := cone P x) (initial_in _ _) ?_
    (fun _ m n => internally deg pr m n) ?_
  · intro p mem
    obtain ⟨S,sub,rfl⟩ := (below _ _ _).mp mem
    exact (card_le_card sub).trans size
  rw [cone_power]
  exact pow_le_pow_right₀ (by linarith only [base_one a]) size

def results (deg : Low a f) (t : ℕ) : Finset (Pattern I) :=
  univ.filter fun p => (plan deg).kept t p ∧ p.2 = trim p.1 p.2 ∧ Prime f p.1 p.2

theorem listed (deg : Low a f) : record P x ∈ results deg t ↔ P.card ≤ t ∧ Prime f P x := by
  constructor
  · intro mem
    obtain ⟨_,k,_,p⟩ := mem_filter.mp mem
    exact ⟨k.1,p.transfer (fun i hi => (agree_trim P x i hi).symm)⟩
  rintro ⟨short,pr⟩
  exact mem_filter.mpr ⟨mem_univ _,survive deg pr short,canonical_record _ _,
    pr.transfer (agree_trim P x)⟩

theorem equal_search (deg : Low a f) (t : ℕ) : results deg t = catalogue a t f := by
  ext p
  by_cases c : p.2 = trim p.1 p.2
  · have e := canonical p p.2 c (fun _ _ => rfl)
    rw [e,listed deg,exact_patterns deg]
  exact iff_of_false (fun h => c (mem_filter.mp h).2.2.1)
    (fun h => c (mem_filter.mp h).2.2.1)

theorem capacity (deg : Low a f) (t k : ℕ) :
    ((plan deg).layer t k).card ≤ 2*(a+3)^t := by
  have h := (plan deg).breadth t k
  have eq : H a + 1 = (a:ℝ)+3 := by unfold H; ring
  rw [eq] at h
  exact_mod_cast h

end Direct.Primes.Flow
