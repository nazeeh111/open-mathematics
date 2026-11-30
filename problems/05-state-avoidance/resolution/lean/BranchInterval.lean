import Std

namespace BranchInterval

private def Uniform (lo L stride offset cut : Nat) : Prop :=
  (∀ x, lo ≤ x → x < lo + L → (stride * x + offset) % 512 < cut) ∨
  (∀ x, lo ≤ x → x < lo + L → cut ≤ (stride * x + offset) % 512)

private theorem mixed {lo L stride offset cut : Nat}
    (h : ¬ Uniform lo L stride offset cut) :
    (∃ x, lo ≤ x ∧ x < lo + L ∧ cut ≤ (stride*x+offset)%512) ∧
    (∃ y, lo ≤ y ∧ y < lo + L ∧ (stride*y+offset)%512 < cut) := by
  unfold Uniform at h
  simp only [not_or, Classical.not_forall, not_imp, Nat.not_lt, Nat.not_le] at h
  obtain ⟨⟨x, hx, hx', hv⟩, ⟨y, hy, hy', hw⟩⟩ := h
  exact ⟨⟨x, hx, hx', hv⟩, ⟨y, hy, hy', hw⟩⟩

set_option maxHeartbeats 0 in
 theorem uniformChunk (start L stride offset cut : Nat)
    (hL : 0 < L) (hstride : stride = 1 ∨ stride = 2 ∨ stride = 4)
    (hspan : 3 * L * stride ≤ 512) :
    ∃ lo, start ≤ lo ∧ lo + L ≤ start + 3 * L ∧
      ((∀ x, lo ≤ x → x < lo+L → (stride*x+offset)%512 < cut) ∨
       (∀ x, lo ≤ x → x < lo+L → cut ≤ (stride*x+offset)%512)) := by
  classical
  by_cases h0 : Uniform start L stride offset cut
  · exact ⟨start, by omega, by omega, h0⟩
  by_cases h1 : Uniform (start+L) L stride offset cut
  · exact ⟨start+L, by omega, by omega, h1⟩
  by_cases h2 : Uniform (start+2*L) L stride offset cut
  · exact ⟨start+2*L, by omega, by omega, h2⟩
  obtain ⟨⟨x0, hx0, hx0', hv0⟩, ⟨y0, hy0, hy0', hw0⟩⟩ := mixed h0
  obtain ⟨⟨x1, hx1, hx1', hv1⟩, ⟨y1, hy1, hy1', hw1⟩⟩ := mixed h1
  obtain ⟨⟨x2, hx2, hx2', hv2⟩, ⟨y2, hy2, hy2', hw2⟩⟩ := mixed h2
  rcases hstride with rfl | rfl | rfl
  · have hb : 3 * L * 1 ≤ 512 := hspan
    have hx0q : (1 * x0 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x0 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (1 * y0 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y0 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (1 * x1 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x1 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (1 * y1 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y1 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (1 * x2 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * x2 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (1 * y2 + offset) / 512 = (1 * start + offset) / 512 ∨
        (1 * y2 + offset) / 512 = (1 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega
  · have hb : 3 * L * 2 ≤ 512 := hspan
    have hx0q : (2 * x0 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x0 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (2 * y0 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y0 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (2 * x1 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x1 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (2 * y1 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y1 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (2 * x2 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * x2 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (2 * y2 + offset) / 512 = (2 * start + offset) / 512 ∨
        (2 * y2 + offset) / 512 = (2 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega
  · have hb : 3 * L * 4 ≤ 512 := hspan
    have hx0q : (4 * x0 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x0 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy0q : (4 * y0 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y0 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx1q : (4 * x1 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x1 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy1q : (4 * y1 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y1 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hx2q : (4 * x2 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * x2 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    have hy2q : (4 * y2 + offset) / 512 = (4 * start + offset) / 512 ∨
        (4 * y2 + offset) / 512 = (4 * start + offset) / 512 + 1 := by
      clear hv0 hw0 hv1 hw1 hv2 hw2 h0 h1 h2
      omega
    rcases hx0q with hx0q | hx0q <;>
      rcases hy0q with hy0q | hy0q <;>
      rcases hx1q with hx1q | hx1q <;>
      rcases hy1q with hy1q | hy1q <;>
      rcases hx2q with hx2q | hx2q <;>
      rcases hy2q with hy2q | hy2q <;> omega

end BranchInterval
