import Prophet58.BandMeasure

/-! The corrected lines form an approximate lower envelope. On each
assigned interval the left and right losses add along the chain.
No strict ordering of slopes is assumed. -/

namespace Prophet58.Band
noncomputable section
open Set

def plane (x s r q : ℝ) := x - mix q s r

def line (v : Tile) (q : ℝ) :=
  plane (real v.top) (real v.take) (real v.skip) q - real v.cut

theorem level_sound {v w : Tile} {i : ℕ} (h : level v w i = true) (hi : i ≤ base) :
    line v (real i) ≤ line w (real i) + epsilon := by
  simp only [level,decide_eq_true_eq] at h
  have a := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hi] at a
  have b := base_pos
  have e (t : Tile) :
      (10^12*(base:ℝ)^2)*line t (real i) =
        10^12*((t.top:ℝ)*base-t.take*i-t.skip*(base-i:ℝ)-t.cut*base) := by
    unfold line plane mix real
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 10^12*(base:ℝ)^2 by positivity)
  rw [mul_add,e,e,epsilon]
  linarith only [a]

theorem eps_nn : 0 ≤ epsilon := by norm_num [epsilon]

theorem segment {v w : Tile} {a b q : ℝ} (ha : a ≤ q) (hb : q ≤ b)
    (f : line v a ≤ line w a + epsilon) (g : line v b ≤ line w b + epsilon) :
    line v q ≤ line w q + epsilon := by
  rcases (ha.trans hb).eq_or_lt with e|p
  · rwa [le_antisymm (hb.trans_eq e.symm) ha]
  have h1 := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hb)
  have h2 := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ha)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr p)
  unfold line plane mix at *
  linarith only [h1,h2]

theorem left_link {v w : Tile} {vs : List Tile} (a : v.hi ≤ base)
    (h : link v (w :: vs) = true) {q : ℝ} (hq : 0 ≤ q) (he : q ≤ real v.hi) :
    line v q ≤ line w q + epsilon := by
  simp only [link,Bool.and_eq_true] at h
  have e := level_sound h.1.1.1 (Nat.zero_le base)
  rw [real_zero] at e
  exact segment hq he e (level_sound h.1.1.2 a)

theorem right_link {v w : Tile} {vs : List Tile} (a : v.hi ≤ base)
    (h : link v (w :: vs) = true) {q : ℝ} (hq : real v.hi ≤ q) (he : q ≤ 1) :
    line w q ≤ line v q + epsilon := by
  simp only [link,Bool.and_eq_true] at h
  have e := level_sound h.2 le_rfl
  rw [real_base] at e
  exact segment hq he (level_sound h.1.2 a) e

theorem below {a : ℕ} {v : Tile} {vs : List Tile}
    (h : chain a (v :: vs) = true) {q : ℝ} (hq : 0 ≤ q) (hp : q ≤ real v.hi)
    (w : Tile) (hw : w ∈ v :: vs) :
    line v q ≤ line w q + vs.length*epsilon := by
  induction vs generalizing a v with
  | nil => simp at hw; simp [hw]
  | cons t ts ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp' : q ≤ real t.hi := hp.trans (real_mono h.2.1.1.2.1)
    have e := left_link h.1.1.2.2 h.1.2 hq hp
    rcases List.mem_cons.mp hw with rfl|u
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) eps_nn)
    · have z := ih (a := v.hi) (v := t)
        (by simpa only [chain,Bool.and_eq_true,decide_eq_true_eq] using h.2) hp' u
      rw [List.length_cons,Nat.cast_succ]
      linarith only [e,z]

theorem envelope {a : ℕ} {vs : List Tile} (h : chain a vs = true)
    {v : Tile} (hv : v ∈ vs) {q : ℝ} (lp : real v.lo ≤ q) (up : q ≤ real v.hi)
    (w : Tile) (hw : w ∈ vs) :
    real a ≤ q ∧ q ≤ 1 ∧ line v q ≤ line w q + vs.length*epsilon := by
  induction vs generalizing a w with
  | nil => simp at hv
  | cons t ts ih =>
    have d := h
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at d
    obtain ⟨⟨⟨e,p,r⟩,b⟩,z⟩ := d
    rw [List.length_cons,Nat.cast_succ]
    rcases List.mem_cons.mp hv with rfl|u
    · refine ⟨by rwa [e],up.trans (real_le_one r),?_⟩
      linarith only [below h ((real_nonneg _).trans lp) up w hw,eps_nn]
    · have z0 := ih z u v u
      refine ⟨(real_mono p).trans z0.1,z0.2.1,?_⟩
      rcases List.mem_cons.mp hw with rfl|hw
      · cases ts with
        | nil => simp at u
        | cons y ys =>
          have z1 := (ih z u y List.mem_cons_self).2.2
          have z2 := right_link r b z0.1 z0.2.1
          linarith only [z1,z2]
      · linarith only [(ih z u w hw).2.2,eps_nn]

end
end Prophet58.Band
