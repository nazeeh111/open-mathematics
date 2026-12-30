import KernelMap

/-! The two endpoint lists retain exactly the same number of whole
tile-area periods on either wall. This controls both long-board tests
and the size of the reduced instance for bounded aspect ratios. -/

namespace PalletLoading.Waste
variable {K a b c d W L : ℕ} {A B C D : ℤ}

private theorem sign (big : 2*K<b) {j x : ℤ} (lo : -(K:ℤ)≤j) (hi : j≤K) :
    0≤j+b*x ↔ 0<x ∨ (x=0 ∧ 0≤j) := by
  rcases lt_trichotomy x 0 with h|h|h
  · have t := mul_le_mul_of_nonneg_left (show x≤ -1 by omega) (show 0≤(b:ℤ) by omega)
    rw [mul_neg_one] at t
    omega
  · rw [h,mul_zero]
    omega
  · have t := mul_le_mul_of_nonneg_left (show 1≤x by omega) (show 0≤(b:ℤ) by omega)
    rw [mul_one] at t
    omega

theorem Link.compare (p : Link K a b c d A B C D) (big : 2*K<b) (large : 2*K<d)
    (h : Moves K a b c d A C W L) (k : ℕ) :
    k*(a*b)≤W ↔ k*(c*d)≤L := by
  obtain ⟨i,j,t,lo,hi,low,high,w,l⟩ := h
  have eq (u v : ℕ) (F : ℤ) :
      pair u v F i j t - k*(u*(v:ℤ))=j+v*((i-j)*F+(t-k)*u) := by
    unfold pair; ring
  have le := p.first (i-j) (t-k) (by omega) (by omega)
  have ge := p.first (-(i-j)) (-(t-k)) (by omega) (by omega)
  rw [neg_mul,neg_mul,neg_mul,neg_mul] at ge
  have test : 0≤(W:ℤ)-k*(a*(b:ℤ)) ↔ 0≤(L:ℤ)-k*(c*(d:ℤ)) := by
    rw [w,l,eq,eq,sign big low high,sign large low high]
    omega
  rw [sub_nonneg,sub_nonneg] at test
  exact_mod_cast test

theorem Link.periods (p : Link K a b c d A B C D) (big : 2*K<b) (large : 2*K<d)
    (h : Moves K a b c d A C W L) : W/(a*b)=L/(c*d) := by
  apply le_antisymm
  · exact (Nat.le_div_iff_mul_le (Nat.mul_pos p.hc p.hd)).mpr ((p.compare big large h _).mp (Nat.div_mul_le_self _ _))
  · exact (Nat.le_div_iff_mul_le (Nat.mul_pos p.ha p.hb)).mpr ((p.compare big large h _).mpr (Nat.div_mul_le_self _ _))

#print axioms Link.compare
#print axioms Link.periods
end PalletLoading.Waste
