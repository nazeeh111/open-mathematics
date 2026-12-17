import Direct.DepthPrefix
import Direct.OracleTree

/-! Cut the first r levels. The prescribed budget covers both signs
and arbitrary trees with early leaves or repeated coordinate queries. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Depth

set_option maxHeartbeats 1800000

variable {I J : Type} [DecidableEq I] {q : ℝ} {k r : ℕ}
    {T : UniformBarrier.Tree I} {A : Finset J} {P : J → Finset I} {x : J → Input I}

open UniformBarrier.Tree

/-- The set of coordinates at levels 0 through r-1. -/
def top : ℕ → UniformBarrier.Tree I → Finset I
  | 0, _ => ∅
  | _+1, .leaf _ => ∅
  | r+1, .ask i L R => insert i (top r L ∪ top r R)

theorem top_capacity (T : UniformBarrier.Tree I) (r : ℕ) : (top r T).card+1 ≤ 2^r := by
  induction r generalizing T with
  | zero => simp [top]
  | succ r ih =>
    cases T with
    | leaf => rw [top,card_empty];exact Nat.pow_pos (by decide)
    | ask i L R =>
      rw [top,pow_succ]
      have high := card_insert_le i (top r L ∪ top r R)
      have u := card_union_le (top r L) (top r R)
      have a := ih L
      have b := ih R
      omega

theorem small_path (T : UniformBarrier.Tree I) (y : Input I) :
    ∃ S : Finset I, S.card ≤ height T ∧ Mono T.run S y := by
  induction T with
  | leaf => exact ⟨∅,by simp,fun _ _ => rfl⟩
  | ask i L R hl hr =>
    cases bit : y i with
    | true =>
      obtain ⟨S,h,m⟩ := hr
      refine ⟨insert i S,?_,?_⟩
      · have := card_insert_le i S; rw [height];omega
      intro z e
      have v := e _ (mem_insert_self _ _)
      simp only [run,v,bit,if_true]
      exact m _ fun j hj => e _ (mem_insert_of_mem hj)
    | false =>
      obtain ⟨S,h,m⟩ := hl
      refine ⟨insert i S,?_,?_⟩
      · have := card_insert_le i S; rw [height];omega
      intro z e
      have v := e _ (mem_insert_self _ _)
      simp only [run,v,bit,Bool.false_eq_true,if_false]
      exact m _ fun j hj => e _ (mem_insert_of_mem hj)

theorem path (bound : height T ≤ r+k) (y : Input I) :
    ∃ S : Finset I, S.card ≤ k ∧ Mono T.run (top r T ∪ S) y := by
  induction r generalizing T with
  | zero =>
    obtain ⟨S,a,b⟩ := small_path T y
    exact ⟨S,by omega,by simpa only [top,empty_union] using b⟩
  | succ r ih =>
    cases T with
    | leaf => exact ⟨∅,by simp,fun _ _ => rfl⟩
    | ask i L R =>
      rw [height] at bound
      cases bit : y i with
      | true =>
        obtain ⟨S,a,m⟩ := ih (T := R) (by omega)
        refine ⟨S,a,?_⟩
        rw [top]
        intro z e
        have v := e _ (mem_union_left _ (mem_insert_self i _))
        simp only [run,v,bit,if_true]
        apply m
        intro j hj
        apply e
        rcases mem_union.mp hj with t|t
        · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ t))
        exact mem_union_right _ t
      | false =>
        obtain ⟨S,a,m⟩ := ih (T := L) (by omega)
        refine ⟨S,a,?_⟩
        rw [top]
        intro z e
        have v := e _ (mem_union_left _ (mem_insert_self i _))
        simp only [run,v,bit,Bool.false_eq_true,if_false]
        apply m
        intro j hj
        apply e
        rcases mem_union.mp hj with t|t
        · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ t))
        exact mem_union_right _ t

variable [Fintype I]

theorem weighted (bound : height T ≤ r+k) (kp : 0 < k) (v : Valid A P x T.run) :
    total (k:ℝ) A P ≤ 2*(1+2/(k:ℝ))^(2^r-1 : ℕ) := by
  have pos : (0:ℝ) < k := by exact_mod_cast kp
  have short : ∀ b, Short T.run (top r T) k b := fun _ y _ => path bound y
  refine le_trans (combined pos le_rfl short v) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by
    have h := top_capacity T r;omega)

theorem count (bound : height T ≤ r+k) (kp : 0 < k) (v : Valid A P x T.run)
    (t : ℕ) (short : ∀ j ∈ A, (P j).card ≤ t) :
    (A.card:ℝ) ≤ 2*(1+2/(k:ℝ))^(2^r-1 : ℕ)*(k:ℝ)^t := by
  have p : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have pos : (0:ℝ) < k := by linarith
  have e := sum_le_sum (s := A) fun j hj => pow_le_pow_of_le_one
    (one_div_nonneg.mpr pos.le) ((div_le_one pos).mpr p) (short j hj)
  simp only [sum_const,nsmul_eq_mul] at e
  have h := e.trans (weighted bound kp v)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos pos _)] at h
  exact h

end Direct.Primes.Depth
