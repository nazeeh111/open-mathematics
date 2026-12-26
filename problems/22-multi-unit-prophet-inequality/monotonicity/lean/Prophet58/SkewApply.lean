import Prophet58.SkewComplete
import Prophet58.SkewEdge
import Prophet58.SkewDomain
import Prophet58.DilationComplete

/-! Adjacent gaps over the full range of capacities. -/
namespace Prophet58.Skew
open Real
attribute [local irreducible] Dilation.budget
set_option maxHeartbeats 1400000
variable {k n : ℕ}

theorem natural_iff (hk : k ≤ n) :
    large k n ↔ 625*(n+1) ≤ k*(n+1-k) := by
  unfold large
  have d : k ≤ n+1 := by omega
  rw [← Nat.cast_le (α:=ℝ)]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub d,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]

theorem broad_gain (hk : 1 ≤ k) (ht : k ≤ n) (h : large k n) :
    Dilation.Gain k n := by
  obtain ⟨i,j,rfl,rfl,u⟩ := budgets hk ht h
  obtain ⟨C⟩ := calibration i j
  apply Dilation.from_loss C
  linarith only [margin Moment.Jet.checked C u,u]

theorem strong (hk : 1 ≤ k) (ht : k ≤ n) (h : 1849*((n:ℝ)+1) ≤ k*((n:ℝ)+1-k)) :
    1/(400*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
      IID.ratioInf k n-IID.ratioInf k (n+1) := by
  have d : 43 ≤ size k n := by
    unfold size
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  have a : large k n := by unfold large;linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  have p : 0 < (n:ℝ)+1-k := by linarith only [(Nat.cast_le (α:=ℝ)).mpr ht]
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr (show 0 < n by omega)
  have j : (1/(400*(n:ℝ)))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) = 5/2*requested k n := by
    unfold requested
    rw [← mul_assoc (5/2:ℝ),show 5/2*(1/(1000*(n:ℝ)))=1/(400*n) by field_simp;ring]
  rw [j,requested,units p (by positivity) t]
  refine lt_of_le_of_lt ?_ (IID.skew_bound hk ht a)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold size at d
  linarith only [d]

theorem all_slots (hk : 1 ≤ k) (ht : k ≤ n)
    (h : 24245 ≤ n+1 ∨ 23603 ≤ n+1-k) : Dilation.Gain k n := by
  by_cases o : Reach.outer k n
  · apply Dilation.gain_iff.mpr
    linarith only [requested_pos hk ht,Reach.scaled hk ht o]
  unfold Reach.outer at o
  by_cases g : k < 642
  · have u := cap_small
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at u
    have t := u k g
    exact Dilation.along Dilation.certified (by omega) (by omega) (by omega)
  by_cases a : n+1-k < 642
  · obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
    obtain ⟨C⟩ := calibration i j
    apply Dilation.from_loss C
    exact edge_margin Moment.Jet.checked (fun _ => Complex.exists_root)
      (by omega) (by omega) (by omega) C
  apply broad_gain hk ht
  rw [natural_iff ht]
  have b : 642 ≤ n+1-k := by omega
  have u : 642 ≤ k := by omega
  have v : 24245 ≤ n+1 := by omega
  have z : k+(n+1-k)=n+1 := by omega
  generalize n+1-k = m at b z ⊢
  nlinarith only [u,b,v,z]

end Prophet58.Skew
