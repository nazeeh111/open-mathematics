import Prophet58.ChannelStep
import Prophet58.ChannelAffirm
import Prophet58.ChannelMargin
import Prophet58.ChannelSpan

/-! Assembly before the final application to the certified tables. -/
namespace Prophet58.Channel
noncomputable section
open Real
set_option maxHeartbeats 1200000

variable {k t : ℕ}

theorem few (three : ∀ n : ℕ, 3 ≤ n →
      1/(100*n*(n-2:ℝ)) < IID.ratioInf 3 n - IID.ratioInf 3 (n+1))
    (four : ∀ n : ℕ, 4 ≤ n →
      1/(50*n*(n-3:ℝ)) < IID.ratioInf 4 n - IID.ratioInf 4 (n+1))
    (hk : 1 ≤ k) (ht : k ≤ t) (hu : k ≤ 4) (hn : 130000 ≤ t+1) :
    2*requested k t < val k t - val k (t+1) := by
  have a := small hk hu ht
  have p : 130000 ≤ (t:ℝ)+1 := by exact_mod_cast hn
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with h|h|h|h <;> subst k
  · rw [Nat.cast_one,add_sub_cancel_right,mul_assoc,← sq] at a
    exact a.trans_lt (Mesh.drop ht)
  · obtain ⟨i,rfl⟩ : ∃ i, t=1+i+2 := ⟨t-3,by omega⟩
    obtain ⟨C⟩ := calibration 1 i
    exact transfer C (pair_bound (by omega) C)
  · have e := three t ht
    rw [IID.original ht,IID.original (by omega : 3 ≤ t+1)] at e
    rw [Nat.cast_ofNat,show (t:ℝ)+1-3=t-2 by ring] at a
    exact a.trans_lt e
  have f := four t ht
  rw [IID.original ht,IID.original (by omega : 4 ≤ t+1)] at f
  rw [Nat.cast_ofNat,show (t:ℝ)+1-4=t-3 by ring] at a
  have x : 0 < (t:ℝ)-3 := by linarith only [p]
  have y : 0 < (t:ℝ) := by linarith only [p]
  exact a.trans_lt ((one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (50:ℝ) ≤ 100 by norm_num) y.le) x.le)).trans_lt f)

theorem many (grid : Moment.Jet.cover 8 0 0 2 = true)
    (fta : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, Polynomial.IsRoot f z)
    (all : Covers 5 4449)
    (hk : 5 ≤ k) (ht : k ≤ t) (hm : 13 ≤ t+1-k) (hn : 130000 ≤ t+1) :
    2*requested k t < val k t - val k (t+1) := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, t=i+j+2 := ⟨t-i-2,by omega⟩
  obtain ⟨C⟩ := calibration i j
  rcases le_or_gt (i+1) 4449 with a|a
  · obtain ⟨b,r,l,u⟩ := all (i+1) hk a
    exact transfer C (table_margin grid r l u (by unfold size;omega) C)
  rcases le_or_gt (j+2) 4449 with b|b
  · have xl : 125000 ≤ i+1 := by omega
    by_cases q : 15 ≤ j+2
    · exact transfer C (edge_margin grid fta xl q b C)
    apply short_end (by omega) ht
    rw [show i+j+2+1-(i+1)=j+2 by omega]
    exact Affine.Grid.tail_drop grid xl (by omega)
  exact transfer C (middle grid a b (by omega) C)

end
end Prophet58.Channel
