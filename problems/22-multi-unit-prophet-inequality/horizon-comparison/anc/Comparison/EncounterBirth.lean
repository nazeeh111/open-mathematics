import Comparison.Encounter

/-! Marginal values of time interlace. Their differences give the masses
of a particle moving forward from the first observation. The process
can be constructed separately from the calibrated policy. -/
namespace Prophet58.Encounter
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2200000

def inc (L : Law) (i j : ℕ) :=
  online L (i+1) j - online L i j

theorem translation (L : Law) {a b c d e : ℝ} (h : a+e ≤ c) (g : b+e ≤ d) :
    (∫ x, max (x+a) b ∂L.μ) + e ≤ ∫ x, max (x+c) d ∂L.μ := by
  have t : Integrable (fun x => max (x+a) b) L.μ :=
    (L.finite.add (integrable_const _)).sup (integrable_const _)
  have r : Integrable (fun x => max (x+c) d) L.μ :=
    (L.finite.add (integrable_const _)).sup (integrable_const _)
  have s : (∫ x, max (x+a) b + e ∂L.μ) ≤ ∫ x, max (x+c) d ∂L.μ := by
    apply integral_mono (t.add (integrable_const _)) r
    intro x
    change max (x+a) b + e ≤ _
    rcases le_total (x+a) b with e|e
    · rw [max_eq_right e]
      exact g.trans (le_max_right _ _)
    · rw [max_eq_left e,add_assoc]
      exact (add_le_add le_rfl h).trans (le_max_left _ _)
  rwa [integral_add t (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul] at s

theorem between (L : Law) (i j : ℕ)
    (h : inc L i j ≤ inc L i (j+1)) :
    inc L i j ≤ inc L (i+1) (j+1) ∧ inc L (i+1) (j+1) ≤ inc L i (j+1) := by
  have a : online L i j + inc L i j = online L (i+1) j := by unfold inc; ring
  have b : online L i (j+1) + inc L i (j+1) = online L (i+1) (j+1) := by unfold inc; ring
  have lo := translation L a.le ((add_le_add le_rfl h).trans b.le)
  have hi := translation L (c:=online L i j) (d:=online L i (j+1))
    (a:=online L (i+1) j) (b:=online L (i+1) (j+1)) (e:= -inc L i (j+1))
    (by linarith only [a,h]) (by linarith only [b])
  have y : online L (i+1) (j+1) =
      ∫ x, max (x + online L i j) (online L i (j+1)) ∂L.μ := by rw [online]
  have x : online L (i+1+1) (j+1) =
      ∫ x, max (x + online L (i+1) j) (online L (i+1) (j+1)) ∂L.μ := by rw [online]
  rw [← y,← x] at lo hi
  change inc L i j ≤ online L (i+1+1) (j+1) - online L (i+1) (j+1) ∧
    online L (i+1+1) (j+1) - online L (i+1) (j+1) ≤ inc L i (j+1)
  constructor <;> linarith only [lo,hi]

theorem zero (L : Law) (i : ℕ) : inc L i 0 = 0 := by
  cases i <;> simp [inc,online]

theorem full (L : Law) (i j : ℕ) (a : i < j) : inc L i j = mean L := by
  rw [inc,online_full L _ _ a,online_full L _ _ a.le,Nat.cast_succ]
  ring

theorem ordered (L : Law) (i j : ℕ) : inc L i j ≤ inc L i (j+1) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rw [zero,full L 0 1 (by omega)]; exact L.positive.le
    | succ j => rw [full L 0 (j+1) (by omega),full L 0 (j+1+1) (by omega)]
  | succ i h =>
    have l := (between L i j (h _)).1
    cases j with
    | zero => rwa [zero L (i+1),← zero L i]
    | succ j => exact (between L i j (h _)).2.trans l

def density (L : Law) (i j : ℕ) := inc L i (j+1) - inc L i j

theorem density_pos (L : Law) (i j : ℕ) : 0 ≤ density L i j :=
  sub_nonneg.mpr (ordered L i j)

def flux (L : Law) (i j : ℕ) := inc L i (j+1) - inc L (i+1) (j+1)

theorem flux_bounds (L : Law) (i j : ℕ) :
    0 ≤ flux L i j ∧ flux L i j ≤ density L i j := by
  obtain ⟨h,g⟩ := between L i j (ordered L i j)
  exact ⟨sub_nonneg.mpr g,sub_le_sub_left h _⟩

theorem flow (L : Law) (i j : ℕ) :
    density L (i+1) (j+1) = density L i (j+1) - flux L i (j+1) + flux L i j := by
  unfold density flux
  ring

theorem flow_zero (L : Law) (i : ℕ) :
    density L (i+1) 0 = density L i 0 - flux L i 0 := by
  unfold density flux
  rw [zero,zero]
  ring

theorem edge_eq (L : Law) (j b : ℕ) (p w z : ℝ) :
    edge L j b p w z =
      ((b:ℝ)+1-w)*p*(density L (j+b) j-flux L (j+b) j) -
      ((b:ℝ)-z)*(1-p)*flux L (j+b) j := by
  unfold edge gain density flux inc
  rw [show j+1+(b+1)=j+b+1+1 by omega,show j+1+b=j+b+1 by omega,
      show j+(b+1)=j+b+1 by omega]
  simp only [Nat.add_sub_cancel]
  ring

end
end Prophet58.Encounter
