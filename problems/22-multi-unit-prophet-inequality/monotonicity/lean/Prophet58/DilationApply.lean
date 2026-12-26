import Prophet58.DilationMargin
import Prophet58.DilationCover
import Prophet58.DilationEdge
import Prophet58.ReachComplete

/-! The signed comparison applied to the original infima. -/
namespace Prophet58.Dilation
noncomputable section
open Real
set_option maxHeartbeats 1600000

def Gain (k n : ℕ) : Prop :=
  1/(10000*(n:ℝ))*√(k/(((n:ℝ)+1)*((n:ℝ)+1-k))) <
    IID.ratioInf k n-IID.ratioInf k (n+1)

variable {k n : ℕ} {f : ℕ → ℕ}

theorem gain_iff : Gain k n ↔
    (1/10)*requested k n < IID.ratioInf k n-IID.ratioInf k (n+1) := by
  unfold Gain requested
  rw [show (10000:ℝ)*n=10*(1000*n:ℝ) by ring,← mul_assoc (1/10:ℝ),
    div_mul_div_comm,one_mul]

theorem Gain.strict (a : Gain k n) (hk : 1 ≤ k) (ht : k ≤ n) :
    IID.ratioInf k (n+1) < IID.ratioInf k n :=
  sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 1/10)
    (requested_pos hk ht)).trans (gain_iff.mp a))

theorem from_loss (C : Calibration k n)
    (v : Prophet58.scale k n/10000 < deficit C.t - cost (n+2) C.t) :
    Gain (k+1) (k+n+2) := by
  rw [gain_iff,show k+n+2+1=k+n+3 by omega,IID.original (by omega : k+1 ≤ k+n+2),
    IID.original (by omega : k+1 ≤ k+n+3)]
  exact transfer C v

theorem along (w : Covered 5 2616 f) (lo : 5 ≤ k) (hi : k ≤ 2616)
    (hm : f k ≤ n+1-k) : Gain k n := by
  obtain ⟨a,_,b,z,hb,hz,l,r,s⟩ := w k lo hi
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  obtain ⟨C⟩ := calibration i j
  exact from_loss C (table_gap Moment.Jet.checked hb hz l r (by omega) C)

theorem long (w : Covered 5 2616 f) (hk : 1 ≤ k) (ht : k ≤ n)
    (hn : 58616 ≤ n+1 ∨ 56000 ≤ n+1-k) : Gain k n := by
  by_cases h : Reach.outer k n
  · apply gain_iff.mpr
    linarith only [requested_pos hk ht, Reach.scaled hk ht h]
  unfold Reach.outer at h
  rcases le_or_gt k 2616 with l|l
  · exact along w (by omega) l ((w k (by omega) l).2.1.trans (by omega))
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=i+j+2 := ⟨n-i-2,by omega⟩
  obtain ⟨C⟩ := calibration i j
  have nh : 58616 ≤ i+j+3 := by omega
  apply from_loss C
  rcases le_or_gt (j+2) 2616 with q|q
  · exact edge_margin Moment.Jet.checked (fun _ => Complex.exists_root)
      (by omega) (by omega) q C
  exact middle Moment.Jet.checked l q nh C

end
end Prophet58.Dilation
