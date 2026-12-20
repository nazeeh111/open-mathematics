import Prophet58.CoinTransfer
import Prophet58.MomentData
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The application uses the verified subdivision for the loss and
Mathlib's proof of the fundamental theorem of algebra. -/
namespace Prophet58
noncomputable section
open Real

namespace Coin

theorem finite_product {m i : ℕ} (G : Grid m) (h : i ≤ G.N) :
    Coin.split (G.pgf i) :=
  recurse (fun _ => Complex.exists_root) (G.moments h).1 (G.real_roots h)

theorem deletion_cost {m : ℕ} {cap : ℝ} {T : Tree}
    (hm : 13 ≤ m+2) (v : Valid (m+2) cap (feedback m) (m+2) (m+2) T) :
    cost (m+2) T ≤ 399/1000*√(7/54*((m:ℝ)+2)) :=
  cost_bound (fun _ => Complex.exists_root) hm v

end Coin
namespace IID
variable {k T : ℕ}

theorem coin_bound (hk : 1 ≤ k) (ht : k ≤ T) (h : Coin.zone k T) :
    √(k*((T:ℝ)+1-k)/((T:ℝ)+1)) / (4000*((T:ℝ)+1-k)*T) <
      ratioInf k T - ratioInf k (T+1) := by
  rw [original ht,original (ht.trans (Nat.le_succ _))]
  exact Coin.transfer Moment.Jet.checked (fun _ => Complex.exists_root) hk h

theorem coin_decreasing (hk : 1 ≤ k) (ht : k ≤ T) (h : Coin.zone k T) :
    ratioInf k (T+1) < ratioInf k T :=
  sub_pos.mp ((Coin.positive hk ht).trans (coin_bound hk ht h))

theorem coin_seeded {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] (hk : 1 ≤ k) (ht : k ≤ T) (h : Coin.zone k T) :
    Coin.gain k T < seededValue ν k T - seededValue ν k (T+1) := by
  rw [seeded_original,seeded_original]
  exact coin_bound hk ht h

end IID
end
end Prophet58
