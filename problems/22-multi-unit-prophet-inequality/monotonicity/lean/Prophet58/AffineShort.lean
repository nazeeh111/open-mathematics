import Prophet58.AffineDrop
import Prophet58.AffineCap
import Prophet58.SecondDrop
import Prophet58.ThirdDrop

/-! Unbounded capacity at the first two nontrivial grid sizes. -/
namespace Prophet58.Affine.Grid
noncomputable section

def Chart (n q c : ℕ) : Prop :=
  ∃ d : Data, d.n=n ∧ d.q=q ∧ d.certificate=true ∧ d.root ≤ c

theorem second (v : Chart 1 1000000 141000000000) (k : ℕ) : Drop (k+1) 2 := by
  obtain ⟨C⟩ := calibration k 0
  have l : 29/200 < deficit C.t := by
    rw [C.exact_deficit]
    exact Second.loss k
  have e : (↑(141000000000:ℕ):ℝ)/S = 141/1000 := by norm_num [S]
  have u := cost_bound (q := 1000000) (c := 141000000000) C (Or.inl (rfl : (0:ℕ)=0)) (by decide)
    (e.le.trans_lt (by linarith only [l])) v
  have s : size (k+1) 2 < 3/2 := by
    nlinarith only [size_lt (show 0 < (k:ℝ)+1 by positivity) (show (0:ℝ)<2 by norm_num)]
  apply transfer C
  unfold saving
  rw [e] at u
  norm_num at u ⊢
  linarith only [l,s,u]

theorem third (v : Chart 2 1000000 197660000000) {k : ℕ} (hk : 1 ≤ k) : Drop (k+1) 3 := by
  obtain ⟨C⟩ := calibration k 1
  have l : 202/1000 < deficit C.t := by
    rw [C.exact_deficit]
    rcases hk.eq_or_lt with rfl|h
    · exact Third.loss_two
    · exact Third.loss h
  have e : (↑(197660000000:ℕ):ℝ)/S = 19766/100000 := by norm_num [S]
  have u := cost_bound (q := 1000000) (c := 197660000000) C (Or.inl (rfl : (0:ℕ)=0)) (by decide)
    (e.le.trans_lt (by linarith only [l])) v
  have s : size (k+1) 3 < 1733/1000 := by
    nlinarith only [size_lt (show 0 < (k:ℝ)+1 by positivity) (show (0:ℝ)<3 by norm_num)]
  apply transfer C
  unfold saving
  rw [e] at u
  norm_num at u ⊢
  linarith only [l,s,u]

end
end Prophet58.Affine.Grid
