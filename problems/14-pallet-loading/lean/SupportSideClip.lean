import SupportClip

/-! A sharp clipping interval for normalized tests. Once a ratio
reaches b, each remaining replacement of b is worth at least b
copies of the unit. The final supporting line is then active. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b k l m z w X Y : ℕ}

/-- Each missing copy of b frees room for at most b additional unit
sides. The final line is active from ratio b onwards. -/
theorem last_wall (ha : 0<a) (hb : 0<b) (large : b*m≤z) :
    wall W a b m z = W%b/a*m+W/b*z := by
  have sum : W/b*b+W%b=W := by rw [mul_comm,Nat.div_add_mod]
  apply le_antisymm
  · apply (wall_le_iff ha hb).mpr
    intro i j fit
    have u : j≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le u
    rw [ht,add_mul] at sum
    have left : i≤W%b/a+t*b := by
      by_contra bad
      have e := Nat.mul_le_mul_right a (show W%b/a+1+t*b≤i by omega)
      have f : W%b < (W%b/a+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
      have g := Nat.le_mul_of_pos_right (t*b) ha
      rw [add_mul] at e
      omega
    have bound := Nat.mul_le_mul_right m left
    rw [add_mul,mul_assoc t] at bound
    have gain := Nat.mul_le_mul_left t large
    rw [ht,add_mul]
    omega
  · apply ((wall_le_iff ha hb).mp le_rfl) (W%b/a) (W/b)
    have := Nat.div_mul_le_self (W%b) a
    omega

private theorem growth (hm : 0<m) (X Y t : ℕ) :
    bar (X+t) Y m ≤ bar X Y m + t*(Y%m) := by
  have base : bar X (Y%m) m ≤ X*(Y%m) :=
    (min_le_left _ _).trans (Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _))
  have h := enlarge hm (Nat.le_add_right X t) le_rfl (Nat.sub_add_cancel base).le
  rw [add_mul] at h
  simp only [bar,Nat.mod_mod] at h base ⊢
  omega

private theorem advance (ha : 0<a) (hb : 0<b) (hm : 0<m) (cap : k≤W/b*(H/a))
    (h : Pass W H a b k l m (min z (b*m)) w) : Pass W H a b k l m z w := by
  rcases le_total z (b*m) with low|high
  · rwa [min_eq_left low] at h
  rw [min_eq_right high] at h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le high
  let A := wall W a b m (b*m)
  let B := wall H a b m w
  have x : wall W a b m (b*m+t)=A+W/b*t := by
    unfold A
    rw [last_wall ha hb (Nat.le_add_right _ _),last_wall ha hb le_rfl]
    ring
  have y : H/a≤B/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    have f : FitsInto H a b B m w := (wall_le_iff ha hb).mp le_rfl
    simpa using f (H/a) 0 (by simpa using Nat.div_mul_le_self H a)
  have cost : k*(t*m)+bar (A+W/b*t) B m ≤ bar A B m+W/b*t*B := by
    calc
      _ ≤ W/b*(B/m)*(t*m)+(bar A B m+W/b*t*(B%m)) :=
        add_le_add (Nat.mul_le_mul_right _ (cap.trans (Nat.mul_le_mul_left _ y)))
          (growth hm _ _ _)
      _ = bar A B m+W/b*t*(m*(B/m)+B%m) := by ring
      _ = _ := by rw [Nat.div_add_mod]
  unfold Pass at h ⊢
  rw [x,add_mul A,add_mul (b*m),mul_add k]
  dsimp only [A,B] at cost ⊢
  omega

theorem clip_side (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (first : k≤W/b*(H/a)) (second : l≤W/a*(H/b))
    (h : Pass W H a b k l m (min z (b*m)) (min w (b*m))) :
    Pass W H a b k l m z w := by
  have e := advance ha hb hm first h
  rw [mul_comm] at second
  exact (advance ha hb hm second e.turn).turn

/-- For b no longer than the first wall, the board area itself
suffices as the positive replacement in the first cap. -/
theorem area_cap (ha : 0<a) (order : a≤b) (wide : b≤W) (hh : 0<H)
    (h : Pass W H a b k l 1 (W*H) 1) : k≤W/b*(H/a) := by
  have hb := ha.trans_le order
  have x : b*1≤W*H := by rw [mul_one]; exact wide.trans (Nat.le_mul_of_pos_right _ hh)
  have y : wall H a b 1 1 ≤ H/a := by
    apply (wall_le_iff ha hb).mpr
    intro i j fit
    rw [mul_one,mul_one,Nat.le_div_iff_mul_le ha,add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ order) _).trans fit
  have small : W%b/a*(H/a)<W*H := by
    have p := (Nat.div_le_self (W%b) a).trans_lt ((Nat.mod_lt W hb).trans_le wide)
    exact (Nat.mul_le_mul_left _ (Nat.div_le_self H a)).trans_lt
      (Nat.mul_lt_mul_of_pos_right p hh)
  unfold Pass at h
  have cost := h.trans (Nat.mul_le_mul_left _ y)
  simp only [last_wall ha hb x,mul_one] at cost
  rw [show (W%b/a+W/b*(W*H))*(H/a)=W%b/a*(H/a)+W/b*(H/a)*(W*H) by ring] at cost
  by_contra bad
  have g := Nat.mul_le_mul_right (W*H) (show W/b*(H/a)+1≤k by omega)
  rw [add_mul,one_mul] at g
  omega

#print axioms last_wall
#print axioms clip_side
#print axioms area_cap
end PalletLoading.Support
