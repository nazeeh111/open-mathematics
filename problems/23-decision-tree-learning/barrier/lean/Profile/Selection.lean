import Barrier.Validation

/-! Two checks against the original target, after sampling an
auxiliary slice for each learner output. All estimates count finite
sets. The decision procedure never computes a true error rate. -/

open Finset UniformBarrier UniformBarrier.Validation
open scoped BigOperators Classical
noncomputable section
namespace Profile

abbrev DT := UniformBarrier.Tree
abbrev Batch (I : Type) (m : ℕ) := Fin (4*m) → Input I

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem union_cost {g e n : ℕ} (total : g + e = n) (t : ℕ) :
    n * n^t ≤ n * g^t + t * e * n^t := by
  have gm : g ≤ n := by omega
  induction t
  · simp
  rename_i t ih
  rw [pow_succ, pow_succ g]
  linarith only [Nat.mul_le_mul_right n ih, congrArg (fun x => n * g^t * x) total,
    Nat.mul_le_mul_left (n*e) (Nat.pow_le_pow_left gm t)]

private theorem test_cost {g e n : ℕ} (total : g + e = n) (t : ℕ) :
    (n + t*e)*g^t ≤ n*n^t := by
  have gm : g ≤ n := by omega
  induction t
  · simp
  rename_i t ih
  rw [pow_succ, pow_succ n]
  linarith only [Nat.mul_le_mul_right n ih, congrArg (fun x => n * g^t * x) total,
    Nat.mul_le_mul_left ((t+1)*e*g^t) gm]

variable {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype D]
    {m : ℕ} (f : Input I → Bool)

/-- If the mean error over a uniform choice of slice is at most
1/(64m), a fresh batch accepts with probability at least 15/16. -/
theorem mean_pass (pick : D → DT I)
    (avg : 64*m * (∑ d, errors f (pick d)) ≤ Fintype.card D * Fintype.card (Input I)) :
    15*Fintype.card (D × Batch I m) ≤
      16*count (fun y : D × Batch I m => passes f (pick y.1) y.2) := by
  let N := Fintype.card (Input I)
  let p := fun d => count (fun v : Batch I m => passes f (pick d) v)
  have each : ∀ d, N*N^(4*m) ≤ N*p d + 4*m*errors f (pick d)*N^(4*m) := by
    intro d
    unfold p count
    rw [pass_count]
    exact union_cost (partition f (pick d)) (4*m)
  have h := sum_le_sum (s := univ) (fun d _ => each d)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, count_prod]
  change 15*(Fintype.card D * N^(4*m)) ≤ 16 * ∑ d, p d
  change 64*m * (∑ d, errors f (pick d)) ≤ Fintype.card D * N at avg
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N from Fintype.card_pos)
  linarith only [h, Nat.mul_le_mul_right (N^(4*m)) avg]

/-- A tree with error greater than 1/m passes a batch of 4m labels
on at most one sixteenth of the possible batches. -/
theorem false_pass (t : DT I) (bad : Fintype.card (Input I) < m * errors f t) :
    16 * count (fun v : Batch I m => passes f t v) ≤ Fintype.card (Batch I m) := by
  let N := Fintype.card (Input I)
  let g := (univ.filter fun x => t.run x = f x).card
  have one : 2*g^m ≤ N^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N from Fintype.card_pos)
    have h : (N + m * errors f t)*g^m ≤ N*N^m := test_cost (partition f t) m
    change N < m * errors f t at bad
    linarith only [h, Nat.mul_le_mul_right (g^m) bad.le]
  unfold count
  rw [pass_count, Fintype.card_fun, Fintype.card_fin, mul_comm 4 m,
    pow_mul, pow_mul]
  have h := Nat.pow_le_pow_left one 4
  rw [mul_pow] at h
  exact h

abbrev Tape (A D I : Type) (m : ℕ) := A × (D × Batch I m)
variable (pick : A → D → DT I)

def accepts (z : Tape A D I m) := passes f (pick z.1 z.2.1) z.2.2

def mistaken (z : Tape A D I m) :=
  accepts f pick z && decide (Fintype.card (Input I) < m * errors f (pick z.1 z.2.1))

def selectTree (z : Tape A D I m × Tape A D I m) :=
  if accepts f pick z.1 then pick z.1.1 z.1.2.1 else pick z.2.1 z.2.2.1

theorem accepted_mass (S : Finset A) (many : 2*Fintype.card A ≤ 3*S.card)
    (avg : ∀ a ∈ S, 64*m * (∑ d, errors f (pick a d)) ≤
      Fintype.card D * Fintype.card (Input I)) :
    5 * Fintype.card (Tape A D I m) ≤ 8 * count (accepts (m := m) f pick) := by
  let V := Fintype.card (D × Batch I m)
  let w := fun a => count (fun z : D × Batch I m => accepts f pick (a,z))
  have h := sum_le_sum (s := S) (fun a ha =>
    show 15*V ≤ 16*w a from mean_pass f (pick a) (avg a ha))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ S)
    (fun _ _ _ => Nat.zero_le _)
  rw [Fintype.card_prod, count_prod]
  change 5*(Fintype.card A*V) ≤ 8 * ∑ a, w a
  linarith only [h, sub, Nat.mul_le_mul_right V many]

theorem mistaken_mass :
    16 * count (mistaken (m := m) f pick) ≤ Fintype.card (Tape A D I m) := by
  have one (a : A) (d : D) :
      16 * count (fun v : Batch I m => mistaken f pick (a,d,v)) ≤
        Fintype.card (Batch I m) := by
    by_cases h : Fintype.card (Input I) < m * errors f (pick a d)
    · simpa only [mistaken, accepts, decide_eq_true h, Bool.and_true] using false_pass f (pick a d) h
    simp only [mistaken,decide_eq_false h,Bool.and_false]
    simp [count]
  have outer (a : A) :
      16 * count (fun y : D × Batch I m => mistaken f pick (a,y)) ≤
        Fintype.card (D × Batch I m) := by
    rw [count_prod,Finset.mul_sum,Fintype.card_prod]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] using
      sum_le_sum (s := univ) (fun d _ => one a d)
  rw [count_prod,Finset.mul_sum,Fintype.card_prod]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] using
    sum_le_sum (s := univ) (fun a _ => outer a)

/-- The first passing output wins, with the second the default.
Only eight times the reciprocal accuracy is spent on extra labels. -/
theorem choose_two (S : Finset A) (many : 2*Fintype.card A ≤ 3*S.card)
    (avg : ∀ a ∈ S, 64*m * (∑ d, errors f (pick a d)) ≤
      Fintype.card D * Fintype.card (Input I)) :
    47 * Fintype.card (Tape A D I m × Tape A D I m) ≤
      64 * (univ.filter fun z : Tape A D I m × Tape A D I m =>
        m * errors f (selectTree f pick z) ≤ Fintype.card (Input I)).card := by
  let ok := univ.filter fun z : Tape A D I m × Tape A D I m =>
    m * errors f (selectTree f pick z) ≤ Fintype.card (Input I)
  let fail := univ.filter fun z : Tape A D I m × Tape A D I m =>
    twice (mistaken f pick) z = true
  let pass := univ.filter fun z : Tape A D I m × Tape A D I m =>
    twice (accepts f pick) z = true
  have cover : pass ⊆ ok ∪ fail := by
    intro z hz
    by_cases low : m * errors f (selectTree f pick z) ≤ Fintype.card (Input I)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,low⟩)
    have right_case : z ∈ fail := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have far := lt_of_not_ge low
      cases h : accepts f pick z.1 with
      | true =>
        simp only [selectTree,h,if_true] at far
        simp only [twice,mistaken,h,decide_eq_true far]
        simp
      | false =>
        have next : accepts f pick z.2 = true := by
          simpa [twice,h] using (mem_filter.mp hz).2
        simp only [selectTree,h,Bool.false_eq_true,if_false] at far
        simp only [twice,mistaken,h,next,decide_eq_true far]
        simp
    exact mem_union_right _ right_case
  have hit := yes_twice _ (accepted_mass f pick S many avg)
  have wrong := no_twice _ (mistaken_mass (m := m) f pick)
  have sub := (card_le_card cover).trans (card_union_le ok fail)
  change 55 * Fintype.card (Tape A D I m × Tape A D I m) ≤ 64*pass.card at hit
  change 8*fail.card ≤ Fintype.card (Tape A D I m × Tape A D I m) at wrong
  change 47 * Fintype.card (Tape A D I m × Tape A D I m) ≤ 64*ok.card
  linarith only [hit,wrong,sub]

end Profile
