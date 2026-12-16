import Intervals
import Splice

/-!
Arc reversal with ordered components. Bridges are nonempty lists and may
have more than two letters. The exponential comparison below uses one factor
per part, not per marked vertex.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge
namespace Adam.Dense
open Finset
noncomputable section

variable {n : ℕ} {T : Fin n → Fin n → Prop}
variable {x w s h u v a b c d : Fin n} {P L R A B : List (Fin n)}

/-- The two displaced pieces yield a directed bridge across two parts. -/
theorem join_pieces (p : Fin n → ℝ)
    (cross : ∀ i ∈ A, ∀ j ∈ B, p i < p j → T i j)
    (ha : Segment T a b A) (hb : Segment T c d B)
    (lt : p b < p c) : Segment T a d (A ++ B) := by
  exact ha.join hb (cross b (List.mem_of_getLast? ha.last) c
    (List.mem_of_mem_head? hb.first) lt)

/-- Restore a good input with two bridges. The nodup premise records
the vertices remaining after removing the pieces from their old positions. -/
theorem bridges_good
    (f : T x w) (rev : ¬ T w x)
    (ha : Segment T a b A) (hp : Segment T u v P) (hb : Segment T c d B)
    (wa : T w a) (bu : T b u) (vc : T v c) (dx : T d x)
    (nd : ([w] ++ A ++ P ++ B ++ [x]).Nodup) :
    let out := [w] ++ A ++ P ++ B ++ [x]
    (out.zip (out.rotate 1)).toFinset ∈ cycles T ∩ {C | (x,w) ∈ C} := by
  have out := ((((Segment.singleton w).join ha wa).join hp bu).join hb vc).join
    (Segment.singleton x) dx
  rw [cycles_inter_eq_image T x w f rev]
  exact ⟨_, ⟨nd, out.chain, out.first, out.last⟩, rfl⟩

/-- In the two-end case the transported segment connects the two bridges.
We verify membership in the original set of arc sets, with the mark. -/
theorem bridges_segment
    (f : T x w) (rev : ¬ T w x)
    (ha : Segment T a b A) (hb : Segment T c d B)
    (hp : Segment T u v P) (hl : Segment T w s L) (hr : Segment T h x R)
    (sa : T s a) (bu : T b u) (vc : T v c) (dh : T d h)
    (nd : (L ++ A ++ P ++ B ++ R).Nodup) :
    let out := L ++ A ++ P ++ B ++ R
    (out.zip (out.rotate 1)).toFinset ∈ cycles T ∩ {C | (x,w) ∈ C} := by
  have out := (((hl.join ha sa).join hp bu).join hb vc).join hr dh
  rw [cycles_inter_eq_image T x w f rev]
  exact ⟨_, ⟨nd, out.chain, out.first, out.last⟩, rfl⟩

/-- An arbitrary number of marks in a part contributes just one linear
factor. The bound is uniform over the sizes and number of the parts. -/
theorem class_product {ι : Type*} (I : Finset ι) (marks : ι → ℝ)
    (k b d : ℝ) (hk : 1 ≤ k) (hb : 0 < b)
    (h : ∀ i ∈ I, 0 ≤ marks i ∧ marks i ≤ b)
    (total : d ≤ 20 * ∑ i ∈ I, marks i) :
    Real.exp (d / (20*(10*k+b))) ≤
      ∏ i ∈ I, (1 + marks i / (2*(1+4*k))) := by
  have kp : 0 < k := by linarith
  have aux : Real.exp ((∑ i ∈ I, marks i)/(10*k+b)) ≤
      ∏ i ∈ I, (1 + marks i / (2*(1+4*k))) := by
    rw [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    simp only [← div_eq_mul_inv]
    refine prod_le_prod (fun i _ => (Real.exp_pos _).le) ?_
    intro i hi
    obtain ⟨hz, hu⟩ := h i hi
    let z := 1 + marks i / (2*(1+4*k))
    have zp : 0 < z := by unfold z; positivity
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [Real.log_inv] at hl
    have le : marks i / (10*k+b) ≤ 1 - z⁻¹ := by
      have hq : 2*(1+4*k)+marks i ≤ 10*k+b := by linarith
      refine le_trans (div_le_div_of_nonneg_left hz (by positivity) hq) ?_
      unfold z
      rw [inv_eq_one_div]
      apply le_of_eq
      field_simp
      ring
    exact (Real.exp_le_exp.mpr (show marks i / (10*k+b) ≤ Real.log z by linarith)).trans
      (Real.exp_log zp).le
  refine le_trans (Real.exp_le_exp.mpr ?_) aux
  field_simp
  linarith

theorem component_step (L U G B z : ℝ)
    (hL : 0 ≤ L) (hG : 4*G ≤ L) (hQ : L ≤ G+B)
    (hB : (Real.exp z - 1)^2 * B ≤ 2 * U) (hz : 4 ≤ z) :
    Real.exp z * L ≤ U := by
  have he : 5 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have big : 8 * Real.exp z ≤ 3 * (Real.exp z - 1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he)]
  have cmp : 3*L ≤ 4*B := by linarith
  have p := mul_le_mul_of_nonneg_right cmp (sq_nonneg (Real.exp z - 1))
  have q := mul_le_mul_of_nonneg_right big hL
  nlinarith only [p, q, hB]

theorem component_exponent (k b d M : ℝ)
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hd : 1152*k*b ≤ d)
    (ht : 1152^2*k^2*b*(b+Real.log (10*k)) ≤ d^2)
    (hm : d ≤ 768*k*b*M) :
    4 ≤ d/(20*(10*k+b)) ∧
      (10*k)^8 ≤ Real.exp (M*(d/(20*(10*k+b)))) := by
  have kp : 0 < k := by linarith
  have bp : 0 < b := by linarith
  have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 10*k)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr hb), mul_nonneg bp.le (sub_nonneg.mpr hk)]
  have hs : (10*k+b)*Real.log (10*k) ≤ 10*k*(b+Real.log (10*k)) := by
    nlinarith [mul_le_mul_of_nonneg_right hl bp.le]
  have h1 : 8*20*(10*k+b)*Real.log (10*k)*(768*k*b) ≤ d^2 := by
    have hl' : 0 ≤ Real.log (10*k) := Real.log_nonneg (by linarith)
    refine le_trans ?_ ht
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ k*b by positivity),
      show 0 ≤ k^2*b*(b+Real.log (10*k)) by positivity]
  have hx : 8*Real.log (10*k) ≤ M * (d/(20*(10*k+b))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 768*k*b)
    nlinarith only [h1, mul_le_mul_of_nonneg_right hm dp.le]
  have h2 := Real.exp_le_exp.mpr hx
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < 10*k)] at h2
  exact h2

/-- Finite transfer certificate on simple paths. The combinatorial part
of the paper proves the three counting inequalities and the end bounds. -/
theorem component_descent
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i))
    (k b d : ℝ) (M : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hd : 1152*k*b ≤ d)
    (hscale : 1152^2*k^2*b*(b+Real.log (10*k)) ≤ d^2)
    (hm : d ≤ 768*k*b*M)
    (F : ℕ → Finset (Fin n × Fin n)) (G B : ℕ → ℝ)
    (ha : ∀ i ≤ M, F i ⊆ F M) (hT : F M ⊆ arcSet T)
    (hg : ∀ j < M, 4*G j ≤ intervalLoss T (F j))
    (hw : ∀ j < M, (Real.exp (d/(20*(10*k+b)))-1)^2*B j ≤
      2*intervalLoss T (F (j+1)))
    (hs : ∀ j < M, intervalInputs T (F j) ≤ G j + B j)
    (h₀ : 0 < intervalLoss T (F 0))
    (hend : intervalLoss T (F M) ≤ 2*k*(10*k)^6*intervalLoss T (F 0)) :
    ∃ e ∈ F M, (cycles (reverse T e.1 e.2)).ncard < (cycles T).ncard := by
  obtain ⟨hr, hx⟩ := component_exponent k b d M hk hb hd hscale hm
  by_contra! bad
  let L := fun i => intervalLoss T (F i)
  let z := d/(20*(10*k+b))
  have step (j : ℕ) (hj : j < M) : Real.exp z * L j ≤ L (j+1) := by
    have hlj : L j ≤ intervalInputs T (F j) := by
      apply sum_le_sum
      intro e he
      have h := margin_eq hirr ht e (hT (ha j hj.le he))
      have hi : ((cycles T).ncard : ℝ) ≤ (cycles (reverse T e.1 e.2)).ncard := by
        exact_mod_cast bad e (ha j hj.le he)
      unfold margin at h
      linarith
    exact component_step _ _ _ _ z
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (hg j hj)
      (hlj.trans (hs j hj)) (hw j hj) hr
  have h₁ := nested_load L M z step
  have h₂ := mul_le_mul_of_nonneg_right hx h₀.le
  have h₃ : 2*k*(10*k)^6 < (10*k)^8 := by
    have kp : 0 < k := by linarith
    rw [show (10*k)^8 = (10*k)^2*(10*k)^6 by ring]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    nlinarith
  exact (not_le.mpr (mul_lt_mul_of_pos_right h₃ h₀)) (h₂.trans (h₁.trans hend))

end
end Adam.Dense
