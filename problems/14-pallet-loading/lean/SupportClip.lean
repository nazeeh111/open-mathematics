import SupportUnits

/-! Beyond the last supporting slope, increasing a ratio cannot give
a stronger test once the pure orientation bound is imposed. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b k l m z w X Y Q : ℕ}

private theorem terminal (ha : 0<a) (hb : 0<b) (large : W*m≤z) :
    wall W a b m z = W%b/a*m+W/b*z := by
  have sum : W/b*b+W%b=W := by rw [mul_comm,Nat.div_add_mod]
  apply le_antisymm
  · apply (wall_le_iff ha hb).mpr
    intro i j fit
    have u : j≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    rcases eq_or_lt_of_le u with e|h
    · subst j
      have d : i≤W%b/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      exact add_le_add (Nat.mul_le_mul_right _ d) le_rfl
    · have p := Nat.le_mul_of_pos_right i ha
      have g := Nat.mul_le_mul_right m (show i≤W by omega)
      have d := Nat.mul_le_mul_right z h
      rw [Nat.succ_mul] at d
      omega
  · apply ((wall_le_iff ha hb).mp le_rfl) (W%b/a) (W/b)
    have := Nat.div_mul_le_self (W%b) a
    omega

private theorem bar_extra (hm : 0<m) (X Y t : ℕ) :
    bar (X+t) Y m ≤ bar X Y m + t*(Y%m) := by
  have base : bar X (Y%m) m ≤ X*(Y%m) :=
    (min_le_left _ _).trans (Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _))
  have h := enlarge hm (Nat.le_add_right X t) le_rfl (Nat.sub_add_cancel base).le
  rw [add_mul] at h
  simp only [bar,Nat.mod_mod] at h base ⊢
  omega

private theorem advance (hm : 0<m) (cap : k≤Q*(Y/m)) (X t : ℕ) :
    k*(t*m)+bar (X+Q*t) Y m ≤ bar X Y m + Q*t*Y := by
  calc
    _ ≤ Q*(Y/m)*(t*m)+(bar X Y m + Q*t*(Y%m)) :=
      add_le_add (Nat.mul_le_mul_right _ cap) (bar_extra hm _ _ _)
    _ = bar X Y m + Q*t*(m*(Y/m)+Y%m) := by ring
    _ = _ := by rw [Nat.div_add_mod]

private theorem extend (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (cap : k≤W/b*(Y/m)) (cost : ℕ)
    (h : k*(min z (W*m)*m)+cost+bar (wall W a b m (min z (W*m))) Y m ≤
      wall W a b m (min z (W*m))*Y) :
    k*(z*m)+cost+bar (wall W a b m z) Y m ≤ wall W a b m z*Y := by
  rcases le_total z (W*m) with low|high
  · rwa [min_eq_left low] at h
  rw [min_eq_right high] at h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le high
  have e : wall W a b m (W*m+t)=wall W a b m (W*m)+W/b*t := by
    rw [terminal ha hb (Nat.le_add_right _ _),terminal ha hb le_rfl]
    ring
  rw [e,add_mul (wall W a b m (W*m))]
  have d := advance hm cap (wall W a b m (W*m)) t
  rw [add_mul (W*m),mul_add k]
  omega

private theorem enough (ha : 0<a) (hb : 0<b) (hm : 0<m) (H w : ℕ) :
    H/a ≤ wall H a b m w / m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  have f : FitsInto H a b (wall H a b m w) m w := (wall_le_iff ha hb).mp le_rfl
  simpa using f (H/a) 0 (by simpa using Nat.div_mul_le_self H a)

/-- A single test in the normalization that sends a to the unit. -/
def Pass (W H a b k l m z w : ℕ) : Prop :=
  k*(z*m)+l*(m*w)+bar (wall W a b m z) (wall H a b m w) m ≤
    wall W a b m z * wall H a b m w

theorem Pass.turn (h : Pass W H a b k l m z w) : Pass H W a b l k m w z := by
  simpa only [Pass,bar,Nat.mul_comm,Nat.add_comm] using h

private theorem horizontal (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (cap : k≤W/b*(H/a)) (h : Pass W H a b k l m (min z (W*m)) w) :
    Pass W H a b k l m z w :=
  extend ha hb hm (cap.trans (Nat.mul_le_mul_left _ (enough ha hb hm H w))) _ h

/-- It suffices to check the two ratios up to W and H respectively. -/
theorem clip (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (first : k≤W/b*(H/a)) (second : l≤W/a*(H/b))
    (h : Pass W H a b k l m (min z (W*m)) (min w (H*m))) :
    Pass W H a b k l m z w := by
  have e := horizontal ha hb hm first h
  rw [mul_comm] at second
  exact (horizontal ha hb hm second e.turn).turn

#print axioms clip
end PalletLoading.Support
