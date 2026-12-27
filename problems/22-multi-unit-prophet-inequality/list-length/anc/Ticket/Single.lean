import Ticket.Bridge

/-! At one slot the first mesh interval costs a first-order error. -/
namespace Prophet58.Ticket
noncomputable section
open Set Threshold Beta
set_option maxHeartbeats 1200000

theorem one_layer {q : ℝ} (hq : q ∈ unit) (s : ℕ) :
    (s:ℝ)*q - pairs s*q^2 ≤ capped q s 1 := by
  induction s with
  | zero => simp [pairs,capped]
  | succ s ih =>
    rw [count q s 0,empty,pairs,Nat.cast_succ]
    have u := mul_le_mul_of_nonneg_left (cap_range hq.1 hq.2 s 1).2 hq.1
    linear_combination ih + u

theorem one_chord {a b t : ℝ} (ha : a ∈ unit) (hb : b ∈ unit)
    (hab : a ≤ b) (ht : t ∈ unit) (s : ℕ) (hs : (s:ℝ)*(b-a) ≤ 1) :
    (1-(s:ℝ)*(b-a))*capped ((1-t)*a+t*b) s 1 ≤
      (1-t)*capped a s 1+t*capped b s 1 := by
  have h : b-a ∈ unit :=
    ⟨sub_nonneg.mpr hab,(sub_le_self _ ha.1).trans hb.2⟩
  have u := one_layer h s
  have c : (s:ℝ)*(b-a)/2 ≤ capped b s 1 := by
    have q := mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg s) h.1)
    have e := mul_le_mul_of_nonneg_right (pairs_eq s).le (sq_nonneg (b-a))
    linarith only [q,e,u,monotone h hb (sub_le_self _ ha.1) s 1,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sq_nonneg (b-a))]
  obtain ⟨l,v⟩ := chord ha hb hab ht s 1
  change error a b t s 1 ≤ pairs s * (t*(1-t)*(b-a)^2) * tail b s 0 at v
  rw [first,mul_one] at v
  unfold error at l v
  have e : t*((s:ℝ)*(b-a)/2) ≤ capped ((1-t)*a+t*b) s 1 := by
    linarith only [l,mul_le_mul_of_nonneg_left c ht.1,
      mul_nonneg (sub_nonneg.mpr ht.2) (cap_range ha.1 ha.2 s 1).1]
  have g : pairs s * (1-t) ≤ (s:ℝ)^2/2 := by
    linarith only [pairs_eq s,Nat.cast_nonneg (α:=ℝ) s,mul_nonneg (pairs_nn s) ht.1]
  have y := mul_le_mul_of_nonneg_right g (mul_nonneg ht.1 (sq_nonneg (b-a)))
  have x := mul_le_mul_of_nonneg_left e (mul_nonneg (Nat.cast_nonneg s) h.1)
  linear_combination v + y + x

theorem one_reward (L : Law) (n m : ℕ) (hs : m+2 ≤ n+1) :
    (1-(↑(m+2:ℕ):ℝ)*(1/((n:ℝ)+1))) * prophet L (m+2) 1 ≤
      prophet (sample L n).law (m+2) 1 := by
  have h : (↑(m+2:ℕ):ℝ)*(1/((n:ℝ)+1)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hs
  rw [← Nat.zero_add m]
  apply reward L n 0 m
  intro q hq
  rw [curve_mass,Nat.zero_add]
  have a := x_range n ((index n q).trans (Nat.le_succ n))
  have b := x_range n (Nat.succ_le_succ (index n q))
  have v := one_chord a b (x_mono n (Nat.le_succ _)) (frac_range n hq)
    (m+2) (by rw [dx]; exact h)
  rw [dx,bary] at v
  exact v

end
end Prophet58.Ticket
