import Ticket.Chord
import Ticket.Layers
import Ticket.Sample

/-! A quantitative comparison for the empirical distribution obtained from
an arbitrary law by taking equal-mass block averages. -/
namespace Prophet58.Ticket
noncomputable section
open Set MeasureTheory Filter Threshold

variable (L : Law) (n k m : ℕ)
set_option maxHeartbeats 1000000

theorem lower_sample {p : ℝ} (hp : p ∈ unit) :
    lowerCurve L n p ≤ integrated (sample L n).law p := by
  rw [lower_eq L n hp]
  have i := (index n p).trans (Nat.le_succ n)
  have j := Nat.succ_le_succ (index n p)
  obtain ⟨u,v⟩ := frac_range n hp
  have a := mul_le_mul_of_nonneg_left (at_node L n _ i) (sub_nonneg.mpr v)
  have b := mul_le_mul_of_nonneg_left (at_node L n _ j) u
  have e := j_chord (sample L n).law (x_range n i).1 (x_range n j).1 (frac_range n hp)
  rw [bary] at e
  exact (add_le_add a b).trans e

theorem reward {c : ℝ}
    (test : ∀ q ∈ unit, c * Beta.capped q (k+m+2) (k+1) ≤ supply k m (interp n q)) :
    c * prophet L (k+m+2) (k+1) ≤ prophet (sample L n).law (k+m+2) (k+1) := by
  have e := supply_mono k m (lower_cont L n) (continuous_reward (sample L n).law)
    (fun _ p => lower_sample L n p)
  rw [interchange] at e
  exact (lift_count L n k m test).trans e

theorem multi_mass {q : ℝ} (hq : q ∈ unit) :
    (1-((↑(k+1+m+2:ℕ):ℝ)^2/2)*(1/((n:ℝ)+1))^2) *
      Beta.capped q (k+1+m+2) (k+2) ≤ supply (k+1) m (interp n q) := by
  have a := x_range n ((index n q).trans (Nat.le_succ n))
  have b := x_range n (Nat.succ_le_succ (index n q))
  have h := multi a b (x_mono n (Nat.le_succ _)) (frac_range n hq) (k+1+m+2) k
  rw [dx,bary] at h
  rw [curve_mass]
  exact h

theorem multi_reward {s j : ℕ} (hj : 2 ≤ j) (hs : j < s) :
    (1-(s:ℝ)^2/2*(1/((n:ℝ)+1))^2)*prophet L s j ≤ prophet (sample L n).law s j := by
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le hs
  rw [show s = k+1+m+2 by omega,show j=k+1+1 by omega]
  exact reward L n (k+1) m (fun _ hq => multi_mass n k m hq)

end
end Prophet58.Ticket
