import Complement

/-! Maximum sensor error and exchange identities with mean absolute
maximal minors. The comparison of reciprocal laws is in Complement. -/
noncomputable section
namespace CriticalFrames
open Finset
variable {m n p : ℕ}

/-- At the critical count the squared lower bound for the maximum
amplitude error is exactly the corresponding square-block inequality. -/
theorem maximum_amplitude_iff (A : Rows n m) (count : n + 1 = 2*m)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x y : Vec m, ∃ i, t * min (sqSize (x-y)) (sqSize (x+y)) ≤
        (|A i x| - |A i y|)^2) ↔
    (∀ S : Finset (Fin n), S.card = m → ∀ u, ∃ i ∈ S, t * sqSize u ≤ (A i u)^2) := by
  classical
  constructor
  · intro h S hs u
    have hc : Sᶜ.card < m := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨v,hv,hz⟩ := large_kernel A Sᶜ hc u
    let x := v+u
    let y := v-u
    have hu : x-y = (2:ℝ) • u := by
      funext i
      simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hw : x+y = (2:ℝ) • v := by
      funext i
      simp only [x,y,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    obtain ⟨i,b⟩ := h x y
    rw [hu,hw,size_smul,size_smul,min_eq_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _)),
        scalar_identity,← map_sub,← map_add,hu,hw,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at b
    by_cases hi : i ∈ S
    · exact ⟨i, hi, by linarith only [b.trans (min_le_left _ _)]⟩
    · have e := b.trans (min_le_right _ _)
      rw [hz i (mem_compl.mpr hi)] at e
      have hn : 0 < S.card := by omega
      obtain ⟨j,hj⟩ := card_pos.mp hn
      exact ⟨j,hj,by linarith only [e,sq_nonneg (A j u)]⟩
  · intro h x y
    let S := univ.filter (fun i => (A i (x-y))^2 ≤ (A i (x+y))^2)
    by_cases hs : m ≤ S.card
    · obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hs
      obtain ⟨i,hi,b⟩ := h T hT (x-y)
      refine ⟨i,?_⟩
      rw [scalar_identity,← map_sub,← map_add,min_eq_left (mem_filter.mp (hTS hi)).2]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans b
    · have hc : m ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hc
      obtain ⟨i,hi,b⟩ := h T hT (x+y)
      have ne : ¬ (A i (x-y))^2 ≤ (A i (x+y))^2 :=
        fun he => (mem_compl.mp (hTS hi)) (mem_filter.mpr ⟨mem_univ _,he⟩)
      refine ⟨i,?_⟩
      rw [scalar_identity,← map_sub,← map_add,min_eq_right (le_of_not_ge ne)]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans b

namespace Geometry
variable {a : ArrayR n m} {b : ArrayR n p}
    {t u : ℝ} {S : Sites n} {i j k : Fin n}

/-- Mean over extensions by a single label. -/
def meanStep (a : ArrayR n m) (T : Sites n) : ℝ :=
  (∑ j ∈ Tᶜ, Real.sqrt (wt a (insert j T))) / (Tᶜ.card : ℝ)

def meanRatio (a : ArrayR n m) (S : Sites n) (i : Fin n) : ℝ :=
  Real.sqrt (wt a S) / meanStep a (S.erase i)

def meanEvaluation (a : ArrayR n m) (S : Sites n) (i j : Fin n) : ℝ :=
  Real.sqrt (wt a (insert j (S.erase i))) / meanStep a (S.erase i)

theorem meanRatio_nonneg (a : ArrayR n m) (S : Sites n) (i : Fin n) :
    0 ≤ meanRatio a S i := by
  exact div_nonneg (Real.sqrt_nonneg _) (div_nonneg
    (sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Nat.cast_nonneg _))

theorem Stable.mean_exchange (h : Stable a t) (hs : S.card = m)
    (hi : i ∈ S) (hj : j ∉ S) :
    meanEvaluation a S i j = meanRatio a S i * |ip (a j) (dual a S i)| := by
  unfold meanEvaluation meanRatio
  rw [h.volume_exchange hs hi hj,Real.sqrt_mul (h.weight_pos hs.le).le,
    Real.sqrt_sq_eq_abs]
  ring

theorem CrossOrthogonal.mean_cancel (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (hs : S.card = m) (hc : Sᶜ.card = p)
    (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ Sᶜ) :
    meanRatio a S i * meanEvaluation a S k j * meanEvaluation b Sᶜ j i =
    meanRatio a S k * meanEvaluation a S i j * meanEvaluation b Sᶜ j k := by
  have ci : i ∉ Sᶜ := fun e => mem_compl.mp e hi
  have ck : k ∉ Sᶜ := fun e => mem_compl.mp e hk
  rw [h.mean_exchange hs hk (mem_compl.mp hj),h.mean_exchange hs hi (mem_compl.mp hj),
      g.mean_exchange hc hj ci,g.mean_exchange hc hj ck,
      c.exchange h g hs hc hi hj,c.exchange h g hs hc hk hj,abs_neg,abs_neg]
  ring

theorem CrossOrthogonal.mean_comparison (c : CrossOrthogonal a b)
    (h : Stable a t) (g : Stable b u) (hs : S.card = m) (hc : Sᶜ.card = p)
    (hi : i ∈ S) (hk : k ∈ S) (hj : j ∈ Sᶜ) {L U : ℝ} (lo : 0 ≤ L)
    (x : L ≤ meanEvaluation a S i j) (y : L ≤ meanEvaluation b Sᶜ j k)
    (z : meanEvaluation a S k j ≤ U) (w : meanEvaluation b Sᶜ j i ≤ U) :
    meanRatio a S k * L^2 ≤ meanRatio a S i * U^2 := by
  have z0 : 0 ≤ meanEvaluation a S k j := by
    rw [h.mean_exchange hs hk (mem_compl.mp hj)]
    exact mul_nonneg (meanRatio_nonneg _ _ _) (abs_nonneg _)
  have w0 : 0 ≤ meanEvaluation b Sᶜ j i := by
    rw [g.mean_exchange hc hj (show i ∉ Sᶜ from fun e => mem_compl.mp e hi)]
    exact mul_nonneg (meanRatio_nonneg _ _ _) (abs_nonneg _)
  calc
    _ ≤ meanRatio a S k * meanEvaluation a S i j * meanEvaluation b Sᶜ j k := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul x y lo (lo.trans x)) (meanRatio_nonneg _ _ _)
    _ = _ := (c.mean_cancel h g hs hc hi hk hj).symm
    _ ≤ _ := by
      rw [pow_two,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul z w w0 (z0.trans z)) (meanRatio_nonneg _ _ _)

#print axioms CriticalFrames.maximum_amplitude_iff
#print axioms CriticalFrames.Geometry.Stable.mean_exchange
#print axioms CriticalFrames.Geometry.CrossOrthogonal.mean_cancel
#print axioms CriticalFrames.Geometry.CrossOrthogonal.mean_comparison
end Geometry
end CriticalFrames
end
