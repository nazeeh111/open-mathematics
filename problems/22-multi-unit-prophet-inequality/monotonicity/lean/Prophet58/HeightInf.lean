import Prophet58.HeightBridge
import Prophet58.HeightLaw

/-! The multiplicative guarantee, additive error, and finite witnesses
for a specified target, without any adjacent-horizon hypothesis. -/
namespace Prophet58.Height
noncomputable section
open Threshold IID

variable {k n : ℕ} {B z : ℝ}

def error (k n : ℕ) (B : ℝ) := (n.choose (k+1):ℝ) / ((n:ℝ) * B^k)

theorem original_pos (hk : 1 ≤ k) (hn : k < n) : 0 < ratioInf k n := by
  rw [original hn.le]
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    rw [show n=k+m+2 by omega]
    obtain ⟨A⟩ := maximizer k m
    rw [A.sharp]
    exact inv_pos.mpr A.fee_pos

theorem multiplicative_sample (hk : 1 ≤ k) (hn : k < n) (hb : 1 ≤ B)
    (gap : ratioInf k n < z * share n k B) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧ score k n D.law < z := by
  have hz : 0 < z := pos_of_mul_pos_left ((original_pos hk hn).trans gap)
    (positive hb hk (by omega : 0 < n)).le
  rw [original hn.le] at gap
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    have e : n=k+m+2 := by omega
    rw [e] at gap ⊢
    obtain ⟨D,u,h⟩ := finite (k:=k) (m:=m) (z:=z) hb hz gap
    exact ⟨D,u,by rw [score_eq (by omega)]; exact h⟩

theorem finite_sample (hk : 1 ≤ k) (hn : k < n) (hb : 1 ≤ B)
    (gap : error k n B < z - ratioInf k n) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧ score k n D.law < z := by
  rcases lt_or_ge 1 z with h|h
  · obtain ⟨D,u⟩ := sample_exists hb
    exact ⟨D,u,((score_bounds hk hn.le D.law).2.trans_lt h)⟩
  rw [original hn.le] at gap
  unfold error at gap
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    have e : n=k+m+2 := by omega
    rw [e] at gap ⊢
    obtain ⟨D,u,v⟩ := error_witness (k:=k) (m:=m) (z:=z) hb h gap
    exact ⟨D,u,by rw [score_eq (by omega)]; exact v⟩

theorem retained_inf (hk : 1 ≤ k) (hn : k < n) (hb : 1 ≤ B) :
    share n k B * cappedInf k n B ≤ ratioInf k n := by
  rw [mul_comm]
  by_contra! bad
  obtain ⟨D,u,v⟩ := multiplicative_sample hk hn hb bad
  exact (not_le.mpr v) (cap_upper hk hn.le (sample_within D u))

theorem comparison (hk : 1 ≤ k) (hn : k < n) (hb : 1 ≤ B) :
    0 ≤ cappedInf k n B - ratioInf k n ∧
    cappedInf k n B - ratioInf k n ≤ 1 - share n k B ∧
    1 - share n k B ≤ error k n B := by
  obtain ⟨p,q⟩ := cap_bounds hk hn.le hb
  have u := at_most_one (k:=k) hb (show 0 < n by omega)
  refine ⟨sub_nonneg.mpr p,?_,share_error hb k n (by omega)⟩
  linarith only [retained_inf hk hn hb,mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr u)]

theorem approximate (hk : 1 ≤ k) (hn : k < n) (hb : 1 ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Sample, (∀ i, D.atoms i ≤ B * mean D.law) ∧
      score k n D.law < ratioInf k n + error k n B + ε := by
  apply finite_sample hk hn hb
  linarith only [he]

end
end Prophet58.Height
