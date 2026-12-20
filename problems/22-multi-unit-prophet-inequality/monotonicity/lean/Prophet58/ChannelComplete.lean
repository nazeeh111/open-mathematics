import Prophet58.ChannelLong
import Prophet58.ChannelLimit
import Prophet58.ChannelOpposite
import Prophet58.ChannelData
import Prophet58.AffineComplete
import Prophet58.HeatComplete
import Prophet58.PairComplete
import Prophet58.TrioComplete
import Prophet58.QuartComplete
import Prophet58.CoinComplete

/-! Long horizons, in the original experiment, for all budgets.
The finite remainder is stated as an equivalence. -/
namespace Prophet58
noncomputable section
open Real Filter Topology

namespace Channel
variable {k t : ℕ}

theorem long_step (hk : 1 ≤ k) (ht : k ≤ t) (hn : 130000 ≤ t+1) :
    2*requested k t < val k t - val k (t+1) := by
  rcases le_or_gt k 4 with a|a
  · exact few (fun _ => IID.three_choice) (fun _ => IID.four_choice) hk ht a hn
  rcases le_or_gt (t+1-k) 12 with b|b
  · exact short_end hk ht (Affine.initial hk (by omega) b)
  exact many Moment.Jet.checked (fun _ => Complex.exists_root) checked a ht b hn

def remains (k t : ℕ) : Prop :=
  let m := t+1-k
  5 ≤ k ∧ k ≤ t ∧ t+1 < 130000 ∧ 13 ≤ m ∧
  k*m < 2500*(t+1) ∧ (k < 8*m ∨ (m < 57 ∧ k < 8*m+640))

end Channel

namespace IID
variable {k t : ℕ}

theorem long_bound (hk : 1 ≤ k) (ht : k ≤ t) (hn : 130000 ≤ t+1) :
    1/(500*(t:ℝ))*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
      ratioInf k t-ratioInf k (t+1) := by
  rw [original ht,original (by omega : k ≤ t+1)]
  have l := Channel.long_step hk ht hn
  unfold requested at l
  convert l using 1
  ring

theorem long_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν]
    (hk : 1 ≤ k) (ht : k ≤ t) (hn : 130000 ≤ t+1) :
    1/(500*(t:ℝ))*√(k/(((t:ℝ)+1)*((t:ℝ)+1-k))) <
      seededValue ν k t-seededValue ν k (t+1) := by
  rw [seeded_original,seeded_original]
  exact long_bound hk ht hn

theorem long_limit (hk : 1 ≤ k) (ht : k ≤ t) (hn : 130000 ≤ t+1) :
    let L := ⨅ i : ℕ, ratioInf k (t+i)
    StrictAnti (fun i : ℕ => ratioInf k (t+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧ L + 2/5*Bulk.bonus k t < ratioInf k t :=
  Channel.law_limit hk ht (fun _ h => Channel.long_step hk (ht.trans h) (by omega))

theorem outside_finite (hk : 1 ≤ k) (ht : k ≤ t) (h : ¬Channel.remains k t) :
    ratioInf k (t+1) < ratioInf k t := by
  by_cases q : 130000 ≤ t+1
  · rw [original (by omega : k ≤ t+1),original ht]
    exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 2) (requested_pos hk ht)).trans
      (Channel.long_step hk ht q))
  by_cases p : k ≤ 4
  · rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with e|e|e|e <;> subst k
    · exact sub_pos.mp ((requested_pos hk ht).trans (one_requested ht))
    · exact two_decreasing ht
    · exact three_decreasing ht
    · exact four_decreasing ht
  by_cases e : t+1-k ≤ 12
  · exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 5/2) (requested_pos hk ht)).trans
      (affine_scaled hk ht (by omega)))
  by_cases w : k*(t+1-k) < 2500*(t+1)
  · have z : Coin.zone k t := by
      simp only [Channel.remains] at h
      unfold Coin.zone
      dsimp only
      omega
    exact sub_pos.mp ((Coin.positive hk ht).trans (coin_bound hk ht z))
  apply heat_decreasing hk ht
  have l := (Nat.cast_le (α:=ℝ)).mpr (le_of_not_gt w)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k ≤ t+1)] at l
  push_cast at l
  exact l

theorem finite_reduction :
    (∀ k t : ℕ, 1 ≤ k → k ≤ t → ratioInf k (t+1) ≤ ratioInf k t) ↔
      (∀ k t : ℕ, Channel.remains k t → ratioInf k (t+1) ≤ ratioInf k t) := by
  constructor
  · exact fun p _ _ h => p _ _ ((by decide : 1 ≤ 5).trans h.1) h.2.1
  intro p i n hi hn
  by_cases a : Channel.remains i n
  · exact p i n a
  exact (outside_finite hi hn a).le

end IID
end
end Prophet58
