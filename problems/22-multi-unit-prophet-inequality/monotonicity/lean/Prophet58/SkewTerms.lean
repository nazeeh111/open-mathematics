import Prophet58.BulkLimit
import Prophet58.Seed
import Prophet58.HeatTerms

/-! Parameter conversion and an exact finite antiderivative of
the subtracted term in the adjacent estimate. -/
namespace Prophet58.Skew
noncomputable section
open Real Filter Topology
variable {k T : ℕ}

def large (k T : ℕ) := 625*((T:ℝ)+1) ≤ k*((T:ℝ)+1-k)
def size (k T : ℕ) := √(k*((T:ℝ)+1-k)/((T:ℝ)+1))
def decrease (k T : ℕ) :=
  (59/10000*size k T-144/1000)/(((T:ℝ)+1-k)*T)

theorem persist (h : large k T) {n : ℕ} (hn : T ≤ n) : large k n := by
  have q : (625:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ)+1)
    unfold large at h
    linarith only [h,sq_nonneg (k:ℝ)]
  have v := mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr
    (Nat.cast_le.mpr hn : (T:ℝ) ≤ n))
  unfold large at h ⊢
  linarith only [v,h]

theorem budgets (hk : 0 < k) (hn : k ≤ T) (h : large k T) :
    ∃ i j : ℕ, k=i+1 ∧ T=i+j+2 ∧ 25 ≤ Prophet58.scale i j := by
  have t : k < T := by
    apply lt_of_le_of_ne hn
    intro e
    subst T
    unfold large at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨i,hi⟩ : ∃ i, k=i+1 := ⟨k-1, by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, T=i+j+2 := ⟨T-k-1,by omega⟩
  refine ⟨i,j,hi,hj,?_⟩
  rw [hi,hj] at h
  unfold large at h
  unfold Prophet58.scale
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  push_cast at h
  linarith only [h]

theorem broad (h : large k T) : 25 ≤ size k T := by
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  unfold large at h
  linarith only [h]

theorem min_k (h : large k T) : 1 < k := by
  have t : (1:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ T+1 by positivity)
    unfold large at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) T,sq_nonneg (k:ℝ)]
  exact_mod_cast t

theorem positive (hk : 0 < k) (hn : k ≤ T) (h : large k T) : 0 < decrease k T := by
  have t : 0 < (T:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have a : 0 < (T:ℝ)+1-k := by linarith only [(Nat.cast_le (α := ℝ)).mpr hn]
  exact div_pos (by linarith only [broad h]) (mul_pos a t)

def correction (k T : ℕ) :=
  59/50*Bulk.bonus k T - 144/1000*Heat.window k T

end
end Prophet58.Skew
