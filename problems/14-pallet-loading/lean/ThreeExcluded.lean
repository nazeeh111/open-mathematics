import ThreeColumns
import ThreeProjection

/-! The three line inequalities also exclude the explicit proposed counts.
Together with thin_high and thin_low these are the five waste obstructions. -/
namespace PalletLoading.Samples

variable {W H L b n q : ℕ}

private theorem join (hb : b%3≠0) (w : L/b=q) :
    q*b + L%b = L ∧ (q+1)*b=L+(b-L%b) := by
  have e := Nat.div_add_mod L b
  rw [w,mul_comm] at e
  have z := Nat.mod_lt L (show 0<b by omega)
  rw [add_mul,one_mul]
  omega

private theorem subtract_area {c e s : ℕ} (w : q*b=W+c) (h : s*b=H+e) :
    W*H + q*s*b*b = b*(q*H+s*W)+c*e := by
  linarith only [congrArg (fun t => t*(s*b)) w, congrArg (fun t => t*W) h,
    congrArg (fun t => t*c) h, congrArg (fun t => t*H) w]

theorem exclude_four_four (hb : b%3≠0)
    (w : W/b=4) (h : H/b=4) (wr : W%3=(2*b)%3) (hr : H%3=(2*b)%3)
    (small : (b-W%b)*(b-H%b)+b*(b%3) < W%b*(H%b))
    (area : W*H=n*(3*b)+((b-W%b)*(b-H%b)+b*(b%3))) :
    ¬ RealPacks W H 3 b n := by
  intro p
  have lim := Nat.mul_le_mul_left b (four_four p hb w h wr hr area small)
  have e := subtract_area (join hb w).2 (join hb h).2
  have pos : 0<b := by omega
  linarith only [lim,e,area,pos]

theorem exclude_five_four (hb : b%3≠0)
    (w : W/b=5) (h : H/b=4) (wr : W%3=0) (hr : H%3=(2*b)%3)
    (small : (b-W%b)*(b-H%b) < W%b*(H%b))
    (area : W*H=n*(3*b)+(b-W%b)*(b-H%b)) : ¬ RealPacks W H 3 b n := by
  intro p
  have lim := Nat.mul_le_mul_left b (five_four p hb w h wr hr area small)
  have e := subtract_area (join hb w).2 (join hb h).2
  have pos : 0<b := by omega
  linarith only [lim,e,area,pos]

theorem exclude_three_three (hb : b%3≠0)
    (w : W/b=3) (h : H/b=3) (wr : W%3=(2*b)%3) (hr : H%3=(2*b)%3)
    (small : W%b*(H%b) < (b-W%b)*(b-H%b))
    (area : W*H=n*(3*b)+W%b*(H%b)) : ¬ RealPacks W H 3 b n := by
  intro p
  have lim := Nat.mul_le_mul_left b (three_three p hb w h wr hr area small)
  have pos : 0<b := by omega
  have u := (join hb w).1
  have v := (join hb h).1
  linarith only [lim,area,pos,congrArg (fun t => t*H) u,
    congrArg (fun t => t*(W%b)) v,congrArg (fun t => t*(3*b)) u]

#print axioms exclude_four_four
#print axioms exclude_five_four
#print axioms exclude_three_three
end PalletLoading.Samples
