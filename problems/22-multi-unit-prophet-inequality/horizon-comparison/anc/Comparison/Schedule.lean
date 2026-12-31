import Comparison.Invoice
import Comparison.Evidence

/-! Supply a scalar invoice for each integer selection budget. The
costly part, the spatial table, is checked only once. -/
namespace Prophet58.Support
open Channel

namespace Schedule

def check (a : Angle) (H saving : ℕ) : ℕ → List Invoice → Bool
  | K, [] => decide (a.band.high < K)
  | K, q::qs => q.valid a H K saving && check a H saving (K+1) qs

variable {a : Angle} {H u saving K l m k : ℕ} {qs : List Invoice} {ss : List Patch} {d : ℝ}

theorem lookup (v : check a H saving l qs = true) (kl : l ≤ K)
    (ku : K ≤ a.band.high) : ∃ q : Invoice, q.valid a H K saving = true := by
  induction qs generalizing l with
  | nil =>
    simp only [check,decide_eq_true_eq] at v
    omega
  | cons q qs ih =>
    simp only [check,Bool.and_eq_true] at v
    rcases kl.eq_or_lt with h|h
    · exact ⟨q,h ▸ v.1⟩
    exact ih v.2 h

theorem paid (c : Funnel.checked a H u ss = true)
    (v : check a H saving a.band.low qs = true) (e : 1/d ≤ (saving:ℝ)/S)
    (kl : a.band.low ≤ k+1) (ku : k+1 ≤ a.band.high)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1) : Quote.Paid d k m := by
  obtain ⟨q,h⟩ := lookup v kl ku
  exact Invoice.paid c h e kl ku ml mu

theorem gap (c : Funnel.checked a H u ss = true)
    (v : check a H saving a.band.low qs = true) (e : 1/d ≤ (saving:ℝ)/S)
    (hd : 0 ≤ d) (kl : a.band.low ≤ K) (ku : K ≤ a.band.high)
    (ml : a.B ≤ m+1) (mu : m+1 ≤ a.L+1) :
    1/(d*((K:ℝ)+m)) * Real.sqrt ((K:ℝ)/(((K:ℝ)+m+1)*(m+1))) <
      IID.ratioInf K (K+m) - IID.ratioInf K (K+m+1) := by
  have cc := c
  simp only [Funnel.checked,Bool.and_eq_true] at cc
  have hk := (Angle.good cc.1.1).cap.trans kl
  have hm := (Angle.good cc.1.1).size.trans ml
  cases K with
  | zero => omega
  | succ K =>
    cases m with
    | zero => omega
    | succ m =>
      have z := (paid c v e kl ku ml mu).point hd (by omega) (by omega)
      rw [show K+1+(m+1) = K+m+2 by omega]
      push_cast
      convert z using 1
      ring

end Schedule
end Prophet58.Support
