import Direct.PrimeMass

/-! Finite propagation with a width cutoff. Scores add before the threshold
test. The identities apply to real edge weights, with zero weights allowed. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X] {r : X → ℕ} {H : ℝ}

def disc (H : ℝ) (k : ℕ) := (1/H)^k

def cutoff (H : ℝ) (t k : ℕ) := H^k / (2*(H+1)^t)

def pass (H : ℝ) (t k : ℕ) (u : ℝ) :=
  if k ≤ t ∧ cutoff H t k ≤ u then u else 0

structure Plan (X : Type) [Fintype X] (r : X → ℕ) (H : ℝ) where
  root : X
  start : r root = 0
  base : 1 ≤ H
  w : X → X → ℝ
  pos : ∀ x y, 0 ≤ w x y
  nextRank : ∀ x y, w x y ≠ 0 → r x < r y
  bound : ∀ x, ∑ y, w x y * disc H (r y) ≤ disc H (r x)

namespace Plan
variable (G : Plan X r H) (t : ℕ)

include G in
theorem Hpos : 0 < H := lt_of_lt_of_le zero_lt_one G.base

def round : ℕ → X → ℝ
  | 0, _ => 0
  | k+1, y => (if y = G.root then 1 else 0) +
      ∑ x, pass H t (r x) (round k x) * G.w x y

def score (y : X) := G.round t (r y+1) y

def kept (y : X) := r y ≤ t ∧ cutoff H t (r y) ≤ G.score t y

def sent (x : X) := pass H t (r x) (G.score t x)

theorem stable (k : ℕ) : ∀ y, r y < k → G.round t k y = G.score t y := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => intro y hy; omega
    | succ k =>
      intro y hy
      unfold score
      rw [round,round]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases h : G.w x y = 0
      · rw [h,mul_zero,mul_zero]
      have lt := G.nextRank x y h
      rw [ih k (by omega) x (by omega),ih (r y) hy x lt]

theorem balance (y : X) :
    G.score t y = (if y = G.root then 1 else 0) + ∑ x, G.sent t x * G.w x y := by
  unfold score
  rw [round]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : G.w x y = 0
  · rw [h,mul_zero,mul_zero]
  rw [G.stable t _ _ (G.nextRank x y h)]
  rfl

theorem score_nonneg (y : X) : 0 ≤ G.score t y := by
  have h : ∀ k x, 0 ≤ G.round t k x := by
    intro k
    induction k with
    | zero => intro x; rw [round]
    | succ k ih =>
      intro x
      rw [round]
      refine add_nonneg ?_ (sum_nonneg fun u _ => mul_nonneg ?_ (G.pos u x))
      · split <;> simp
      unfold pass
      split
      · exact ih u
      exact le_rfl
  exact h _ _

theorem sent_kept {x : X} (h : G.kept t x) : G.sent t x = G.score t x :=
  if_pos h

theorem sent_lost {x : X} (h : ¬ G.kept t x) : G.sent t x = 0 :=
  if_neg h

theorem sent_nonneg (x : X) : 0 ≤ G.sent t x := by
  by_cases h : G.kept t x
  · rw [G.sent_kept t h]
    exact G.score_nonneg t x
  rw [G.sent_lost t h]

theorem sent_le (x : X) : G.sent t x ≤ G.score t x := by
  by_cases h : G.kept t x
  · rw [G.sent_kept t h]
  rw [G.sent_lost t h]
  exact G.score_nonneg t x

def debit (v : X → ℝ) (x : X) :=
  G.score t x * v x - G.sent t x * ∑ y, G.w x y * v y

theorem account (v : X → ℝ) : ∑ x, G.debit t v x = v G.root := by
  have add : ∑ y, G.score t y * v y =
      v G.root + ∑ x, G.sent t x * ∑ y, G.w x y * v y := by
    simp only [G.balance t,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,if_true,sum_mul,mul_sum,← mul_assoc]
    rw [sum_comm]
  simp only [debit,sum_sub_distrib,add,add_sub_cancel_right]

def window {H : ℝ} {r : X → ℕ} (k : ℕ) (x : X) := if r x ≤ k then disc H (r x) else 0

include G in
theorem cheap {x : X} {k : ℕ} : 0 ≤ window (H := H) (r := r) k x := by
  unfold window disc
  have hp := G.Hpos
  split
  · exact pow_nonneg (one_div_nonneg.mpr hp.le) _
  exact le_rfl

theorem window_bound (k : ℕ) (x : X) :
    ∑ y, G.w x y * window (H := H) (r := r) k y ≤ window (H := H) (r := r) k x := by
  by_cases hx : r x ≤ k
  · rw [window,if_pos hx]
    refine le_trans (b := ∑ y, G.w x y * disc H (r y)) ?_ (G.bound x)
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (G.pos x y)
    unfold window
    split
    · exact le_rfl
    exact pow_nonneg (one_div_nonneg.mpr G.Hpos.le) _
  have e : ∀ y, G.w x y * window (H := H) (r := r) k y = 0 := by
    intro y
    by_cases h : G.w x y = 0
    · rw [h,zero_mul]
    have lt := G.nextRank x y h
    rw [window,if_neg (by omega),mul_zero]
  simp only [e,sum_const_zero]
  simp only [window,if_neg hx,le_refl]

theorem spent (k : ℕ) (x : X) :
    0 ≤ G.debit t (window (H := H) (r := r) k) x := by
  apply sub_nonneg.mpr
  exact mul_le_mul (G.sent_le t x) (G.window_bound k x)
    (sum_nonneg fun y _ => mul_nonneg (G.pos x y) G.cheap) (G.score_nonneg t x)

theorem edge (k : ℕ) {x : X} (h : r x = k) :
    G.debit t (window (H := H) (r := r) k) x = G.score t x * disc H k := by
  have e : ∀ y, G.w x y * window (H := H) (r := r) k y = 0 := by
    intro y
    by_cases b : G.w x y = 0
    · rw [b,zero_mul]
    have lt := G.nextRank x y b
    rw [window,if_neg (by omega),mul_zero]
  simp only [debit,e,sum_const_zero,mul_zero,sub_zero]
  simp only [window,h,le_refl,if_true]

def layer (k : ℕ) : Finset X := univ.filter fun x => r x = k ∧ G.kept t x

theorem breadth (k : ℕ) : ((G.layer t k).card:ℝ) ≤ 2*(H+1)^t := by
  let v := window (H := H) (r := r) k
  have hp := G.Hpos
  have den : 0 < 2*(H+1)^t := by positivity
  have e : v G.root = 1 := by simp [v,window,G.start,disc]
  have h : ∑ _ ∈ G.layer t k, 1/(2*(H+1)^t) ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ G.layer t k, G.debit t v x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨eq,hx⟩ := (mem_filter.mp hx).2
        dsimp only [v]
        rw [G.edge t k eq]
        have h := hx.2
        rw [eq] at h
        calc
          _ = cutoff H t k * disc H k := by
            rw [cutoff,disc,div_pow,one_pow]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg (one_div_nonneg.mpr hp.le) _)
      _ ≤ ∑ x, G.debit t v x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => G.spent t k x)
      _ = _ := (G.account t v).trans e
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ den,one_mul] at h
  exact h

theorem score_le (x : X) : G.score t x ≤ H^(r x) := by
  let v := window (H := H) (r := r) (r x)
  have e : v G.root = 1 := by simp [v,window,G.start,disc]
  have h : G.debit t v x ≤ ∑ y, G.debit t v y :=
    single_le_sum (f := G.debit t v) (fun y _ => G.spent t (r x) y) (mem_univ x)
  rw [G.account t v,e] at h
  change G.debit t (window (H := H) (r := r) (r x)) x ≤ 1 at h
  rw [G.edge t _ rfl,disc,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_iff₀ (pow_pos G.Hpos _),one_mul] at h
  exact h

/-- To retain a marked vertex, use a set with enough outgoing weight
inside the set, apart from its marked vertex. -/
theorem reach {C : Finset X} {z : X} (hr : G.root ∈ C)
    (short : ∀ x ∈ C, r x ≤ t)
    (cover : ∀ x ∈ C, x ≠ z → 1 ≤ ∑ y ∈ C, G.w x y)
    (budget : ∑ x ∈ C, H^(r x) ≤ (H+1)^t) : G.kept t z := by
  by_contra lost
  let v : X → ℝ := fun x => if x ∈ C then 1 else 0
  have e : v G.root = 1 := if_pos hr
  have trans : ∀ x, (∑ y, G.w x y * v y) = ∑ y ∈ C, G.w x y := by
    intro x
    simp only [v,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hp := G.Hpos
  have den : 0 < 2*(H+1)^t := by positivity
  have term : ∀ x, G.debit t v x ≤ if x ∈ C then cutoff H t (r x) else 0 := by
    intro x
    rw [debit,trans]
    have nonneg : 0 ≤ G.sent t x * ∑ y ∈ C, G.w x y :=
      mul_nonneg (G.sent_nonneg t x) (sum_nonneg fun y _ => G.pos x y)
    by_cases hx : x ∈ C
    · rw [if_pos hx,show v x = 1 from if_pos hx,mul_one]
      by_cases kee : G.kept t x
      · have ne : x ≠ z := by rintro rfl; exact lost kee
        have h := mul_le_mul_of_nonneg_left (cover x hx ne) (G.sent_nonneg t x)
        rw [G.sent_kept t kee,mul_one] at h
        rw [G.sent_kept t kee]
        exact (sub_nonpos.mpr h).trans (div_nonneg (pow_nonneg hp.le (r x)) den.le)
      have h : G.score t x < cutoff H t (r x) :=
        lt_of_not_ge fun le => kee ⟨short x hx,le⟩
      exact (sub_le_self _ nonneg).trans h.le
    rw [if_neg hx,show v x = 0 from if_neg hx,mul_zero]
    exact sub_le_self _ nonneg
  have h : 1 ≤ (∑ x ∈ C, H^(r x))/(2*(H+1)^t) := by
    have f := sum_le_sum (s := univ) (fun x _ => term x)
    rw [G.account t v,e] at f
    simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,cutoff,div_eq_mul_inv,
      ← sum_mul] using f
  rw [le_div_iff₀ den,one_mul] at h
  linarith only [h,budget,den]

end Plan
end Direct.Primes.Flow
