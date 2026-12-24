import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A finite weighted one-sided maximal inequality. A permutation acts as
successor, and all nonempty windows up to a fixed length are considered.
No measure theory is needed for the layer argument.
-/
namespace CriticalFrames
open Finset
variable {ι : Type*}

/-- Finite summation by superlevel sets. The entries b may have either sign. -/
theorem layers (s : Finset ι) (g M b : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hm : ∀ i ∈ s, 0 ≤ M i)
    (weak : ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i ∈ s, if t ≤ M i then b i - t * g i else 0) :
    0 ≤ ∑ i ∈ s, (2 * M i * b i - M i ^ 2 * g i) := by
  classical
  induction s using Finset.strongInductionOn generalizing M b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨k,hk,hmin⟩ := s.exists_min_image M hs
    let d := M k
    have hd : 0 ≤ d := hm k hk
    let X (i : ι) := M i - d
    let B (i : ι) := b i - d*g i
    have hstep (t : ℝ) (ht : 0 < t) :
        0 ≤ ∑ i ∈ s.erase k, if t ≤ X i then B i - t * g i else 0 := by
      have hp := weak (d+t) (add_pos_of_nonneg_of_pos hd ht)
      rw [← sum_erase_add _ _ hk] at hp
      have hn : ¬ d + t ≤ M k := not_le.mpr (show d < d + t by linarith)
      rw [if_neg hn, add_zero] at hp
      refine hp.trans (le_of_eq (sum_congr rfl ?_))
      intro i _
      have he : d+t ≤ M i ↔ t ≤ X i := by unfold X; constructor <;> intro h <;> linarith
      simp only [he]
      split
      · unfold B; ring
      · rfl
    have hprev := ih (s.erase k) (erase_ssubset hk) X B
      (fun i hi => hg i (mem_of_mem_erase hi))
      (fun i hi => sub_nonneg.mpr (hmin i (mem_of_mem_erase hi))) hstep
    have hshift : 0 ≤ ∑ i ∈ s, (2 * X i * B i - X i ^ 2 * g i) := by
      rw [← sum_erase_add _ _ hk]
      have hz : X k = 0 := sub_self _
      simpa only [hz,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] using hprev
    have hlinear : 0 ≤ 2*d * (∑ i ∈ s, B i) := by
      rcases hd.eq_or_lt with he | hp
      · rw [← he, mul_zero, zero_mul]
      have hw := weak d hp
      rw [Finset.sum_ite_of_true hmin] at hw
      exact mul_nonneg (mul_nonneg (by norm_num) hd) hw
    have hquad := mul_nonneg (sq_nonneg d) (sum_nonneg hg)
    have h := add_nonneg (add_nonneg hshift hlinear) hquad
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib] at h
    refine h.trans (le_of_eq (sum_congr rfl ?_))
    intro i _
    unfold X B
    ring

/-- Sum starting at i with the indicated length. -/
noncomputable def window (σ : ι → ι) (f : ι → ℝ) (i : ι) : ℕ → ℝ
  | 0 => 0
  | l+1 => f i + window σ f (σ i) l

theorem window_sub (σ : ι → ι) (g b : ι → ℝ) (t : ℝ) (i : ι) (l : ℕ) :
    window σ (fun k => b k - t*g k) i l =
    window σ b i l - t * window σ g i l := by
  induction l generalizing i with
  | zero => simp [window]
  | succ l ih => rw [window,window,window,ih]; ring

theorem window_pos (σ : ι → ι) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (i : ι) (l : ℕ) : 0 < window σ g i (l+1) := by
  induction l generalizing i with
  | zero => simpa [window] using hg i
  | succ l ih => rw [window]; exact add_pos (hg i) (ih _)

/-- M i is the maximum of the weighted averages over lengths 1 through n. -/
def Maximal (σ : ι → ι) (n : ℕ) (g v M : ι → ℝ) : Prop :=
  (∀ i l, l < n → window σ (fun j => g j * v j) i (l+1) ≤ M i * window σ g i (l+1)) ∧
  (∀ i, ∃ l < n, window σ (fun j => g j * v j) i (l+1) = M i * window σ g i (l+1))

theorem maximal_weak [Fintype ι] (σ : Equiv.Perm ι) (n : ℕ) (g v M : ι → ℝ)
    (hg : ∀ i, 0 < g i) (h : Maximal σ n g v M) (t : ℝ) :
    0 ≤ ∑ i, if t ≤ M i then g i * v i - t*g i else 0 := by
  classical
  let b (i : ι) := g i * v i
  let a (i : ι) := b i - t*g i
  have hs : (range (n+1)).Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  choose l hl hmax using fun i => (range (n+1)).exists_max_image (window σ a i) hs
  let F (i : ι) := window σ a i (l i)
  have hnext (i : ι) (k : ℕ) (hk : k < n) :
      window σ a i (k+1) ≤ a i + F (σ i) := by
    rw [window]
    exact add_le_add_left (hmax (σ i) k (mem_range.mpr (Nat.lt_succ_of_lt hk))) _
  have le (i : ι) :
      F i - F (σ i) ≤ if t ≤ M i then g i * v i - t*g i else 0 := by
    have hfi : F i = window σ a i (l i) := rfl
    have hli := mem_range.mp (hl i)
    have hfnext : 0 ≤ F (σ i) := by
      simpa only [window] using hmax (σ i) 0 (mem_range.mpr (Nat.zero_lt_succ n))
    split
    next ht =>
      change F i - F (σ i) ≤ a i
      by_cases hzero : F i ≤ 0
      · obtain ⟨k,hk,he⟩ := h.2 i
        have hn : 0 ≤ window σ a i (k+1) := by
          rw [show a = fun r => b r - t*g r from rfl,window_sub]
          exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ht (window_pos σ g hg i k).le).trans he.ge)
        linarith only [hzero, hn, hnext i k hk]
      · cases e : l i with
        | zero => rw [e,window] at hfi; exact False.elim (hzero hfi.le)
        | succ k =>
          rw [e] at hli hfi
          linarith only [hfi,hnext i k (Nat.lt_of_succ_lt_succ hli)]
    next ht =>
      have hzero : F i ≤ 0 := by
        rw [hfi]
        cases e : l i with
        | zero => simp [window]
        | succ k =>
          rw [e] at hli
          rw [show a = fun r => b r - t*g r from rfl,window_sub]
          exact sub_nonpos.mpr ((h.1 i k (Nat.lt_of_succ_lt_succ hli)).trans
            (mul_le_mul_of_nonneg_right (le_of_not_ge ht) (window_pos σ g hg i k).le))
      exact sub_nonpos.mpr (hzero.trans hfnext)
  have z := sum_le_sum (s := univ) (fun i _ => le i)
  rw [sum_sub_distrib,Equiv.sum_comp,sub_self] at z
  exact z

theorem maximal_L2 [Fintype ι] (σ : Equiv.Perm ι) (n : ℕ) (g v M : ι → ℝ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 ≤ v i) (h : Maximal σ n g v M) :
    (∑ i, g i * (M i)^2) ≤ 4 * ∑ i, g i * (v i)^2 := by
  have hm (i : ι) : 0 ≤ M i := by
    obtain ⟨k,hk,_⟩ := h.2 i
    have h1 := h.1 i 0 (Nat.zero_lt_of_lt hk)
    simp only [window,add_zero] at h1
    exact le_of_mul_le_mul_right
      (by rw [zero_mul]; exact (mul_nonneg (hg i).le (hv i)).trans h1) (hg i)
  have hsum := layers univ g M (fun i => g i * v i)
    (fun i _ => (hg i).le) (fun i _ => hm i) (fun t _ => maximal_weak σ n g v M hg h t)
  have hineq : (∑ i, g i * M i^2) ≤ 2 * ∑ i, g i * M i * v i := by
    rw [sum_sub_distrib] at hsum
    rw [mul_sum]
    calc
      _ = ∑ i, M i ^ 2 * g i := by apply sum_congr rfl; intros; ring
      _ ≤ ∑ i, 2 * M i * (g i*v i) := sub_nonneg.mp hsum
      _ = _ := by apply sum_congr rfl; intros; ring
  have hc : (∑ i, g i * M i * v i)^2 ≤
      (∑ i, g i * (M i)^2) * ∑ i, g i * (v i)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (fun i _ => mul_nonneg (hg i).le (sq_nonneg (M i)))
      (fun i _ => mul_nonneg (hg i).le (sq_nonneg (v i))) (fun i _ => by ring)
  have hx : 0 ≤ ∑ i, g i * (M i)^2 := sum_nonneg fun i _ => mul_nonneg (hg i).le (sq_nonneg _)
  rcases hx.eq_or_lt with e | hp
  · rw [← e]; exact mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => mul_nonneg (hg i).le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ hp
  have hsq := pow_le_pow_left₀ hx hineq 2
  linarith only [hsq,hc]

section CoordinateBound
variable {κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum the one-sided inequality across coordinates. -/
theorem vector_maximal (σ : Equiv.Perm ι) (n : ℕ) (g : ι → ℝ)
    (v M : ι → κ → ℝ) (L : ℝ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i k, 0 ≤ v i k)
    (hl : ∀ i, (∑ k, (v i k)^2) ≤ L^2)
    (hm : ∀ k, Maximal σ n g (fun i => v i k) (fun i => M i k)) :
    (∑ i, g i * ∑ k, (M i k)^2) ≤ 4 * (∑ i, g i) * L^2 := by
  have b := sum_le_sum (s := univ) (fun k _ =>
    maximal_L2 σ n g (fun i => v i k) (fun i => M i k) hg (fun i => hv i k) (hm k))
  rw [sum_comm, ← mul_sum, sum_comm (s := (univ : Finset κ))] at b
  simp_rw [← mul_sum] at b
  refine b.trans ?_
  rw [mul_assoc, sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hl i) (hg i).le)) (by norm_num)

/-- The lengths on the left may be smaller than either adjacent edge. -/
theorem paired_energy (σ : Equiv.Perm ι) (n : ℕ) (g δ : ι → ℝ)
    (v A B : ι → κ → ℝ) (L : ℝ)
    (hg : ∀ i, 0 < g i) (hx : ∀ i, δ i ≤ g i) (hy : ∀ i, δ i ≤ g (σ.symm i))
    (hv : ∀ i k, 0 ≤ v i k) (hl : ∀ i, (∑ k, (v i k)^2) ≤ L^2)
    (ha : ∀ k, Maximal σ n g (fun i => v i k) (fun i => A i k))
    (hb : ∀ k, Maximal σ.symm n (fun i => g (σ.symm i))
      (fun i => v (σ.symm i) k) (fun i => B i k)) :
    (∑ i, δ i * ∑ k, (max (A i k) (B i k))^2) ≤ 8 * (∑ i, g i) * L^2 := by
  have p := vector_maximal σ n g v A L hg hv hl ha
  have q := vector_maximal σ.symm n (fun i => g (σ.symm i))
    (fun i => v (σ.symm i)) B L (fun i => hg _) (fun i => hv _) (fun i => hl _) hb
  rw [Equiv.sum_comp σ.symm g] at q
  have r := add_le_add p q
  rw [← sum_add_distrib] at r
  refine le_trans (sum_le_sum ?_) (r.trans (le_of_eq (by ring)))
  intro i _
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rcases le_total (A i k) (B i k) with h | h
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_right (hy i) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (hg i).le (sq_nonneg _)))
  · rw [max_eq_left h]
    exact (mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (hg _).le (sq_nonneg _)))

/-- Weighted triangle estimate with c = π/2, h = π√2, D = π in the lift. -/
theorem lift_energy (δ : ι → ℝ) (f M U : ι → κ → ℝ) (diag : ι → ℝ)
    (L c h D : ℝ) (hh : 0 < h) (hc : h^2 = 8*c^2)
    (hd : ∀ i, 0 ≤ δ i) (hs : ∑ i, δ i ≤ D)
    (hdiag : ∀ i, (diag i)^2 ≤ L^2) (hf : ∀ i, ∑ k, (f i k)^2 ≤ L^2)
    (hm : ∑ i, δ i * ∑ k, (M i k)^2 ≤ 8*D*L^2)
    (hu : ∀ i k, (U i k)^2 ≤ (f i k + c * M i k)^2) :
    (∑ i, δ i * ((diag i)^2 + ∑ k, (U i k)^2))
        ≤ D * (1+(1+h)^2) * L^2 := by
  have h₁ : (∑ i, δ i * (diag i)^2) ≤ D * L^2 :=
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdiag i) (hd i))).trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₂ : (∑ i, δ i * ∑ k, (f i k)^2) ≤ D * L^2 :=
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hd i))).trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₃ : h * (∑ i, δ i * ∑ k, (U i k)^2) ≤
      (1+h) * (h * (∑ i, δ i * ∑ k, (f i k)^2) +
                c^2 * (∑ i, δ i * ∑ k, (M i k)^2)) := by
    rw [mul_sum, mul_sum _ _ h, mul_sum _ _ (c^2), ← sum_add_distrib, mul_sum _ _ (1+h)]
    apply sum_le_sum
    intro i _
    have he : h * (∑ k, (U i k)^2) ≤
        (1+h) * (h * (∑ k, (f i k)^2) + c^2 * (∑ k, (M i k)^2)) := by
      rw [mul_sum, mul_sum _ _ h, mul_sum _ _ (c^2), ← sum_add_distrib, mul_sum _ _ (1+h)]
      apply sum_le_sum
      intro k _
      have ht := mul_le_mul_of_nonneg_left (hu i k) hh.le
      linarith only [ht, sq_nonneg (h * f i k - c * M i k)]
    linarith only [mul_le_mul_of_nonneg_left he (hd i)]
  have he := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ hh.le)
    (mul_le_mul_of_nonneg_left hm (sq_nonneg c))) (show 0 ≤ 1+h by linarith)
  have h₄ : (∑ i, δ i * ∑ k, (U i k)^2) ≤ D*(1+h)^2 * L^2 := by
    apply le_of_mul_le_mul_left _ hh
    refine h₃.trans (he.trans (le_of_eq ?_))
    have h₅ := congrArg (fun x : ℝ => x * ((1+h)*D*L^2)) hc
    dsimp only at h₅
    linarith only [h₅]
  simp_rw [mul_add (δ _) (diag _ ^ 2)]
  rw [sum_add_distrib]
  linarith only [h₁,h₄]

end CoordinateBound

end CriticalFrames
#print axioms CriticalFrames.maximal_L2
#print axioms CriticalFrames.vector_maximal
#print axioms CriticalFrames.paired_energy
#print axioms CriticalFrames.lift_energy
