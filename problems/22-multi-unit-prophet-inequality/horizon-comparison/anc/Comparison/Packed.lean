import Comparison.Cell
import Prophet58.ChannelSamples
import Prophet58.ChannelYoung

/-!
Packed ordinates for two profiles. Each lane reads the translated profile
at column l and the supporting profile at column c. The shift in cells
is c - l + r/S, so either direction is allowed.
-/
namespace Prophet58.Support
open Channel Channel.Form

/-- Multiply by a signed difference after cancelling the common part.
This keeps the carry bound independent of the absolute position. -/
private def difference (a b : ℕ) (w : Form) : Form :=
  if b ≤ a then times (a-b) w else -times (b-a) w

/-- The coefficients include a factor of twice the squared scale.
At the middle the endpoint slope is folded into the three weights. -/
private def moved (n x l r : ℕ) (mid side : Bool) : Form :=
  let z := S-r
  let p := row n x (l-1)
  let q := row n x l
  if side then
    times (r*(S+r)) p + times (2*z*(S+r)) q - times (r*z) (row n x (l+1))
  else if mid then
    times (2*r*(S+z)) p + times (z*(S+z)) q - times (r*z) (row n x (l-2))
  else
    times (r*r) (row n x (l-2)) + times (S*S+2*r*z) p + times (z*z) q

/-- The signed speed term minus the unshifted control ordinate. -/
private def contact (n y c l r : ℕ) (mid : Bool) : Form :=
  let a := (c*S+r)*S
  let d := l*S*S
  let p := row n y (c-1)
  let q := row n y c
  if mid then
    difference a d (row n y (c+1) - p) - times (2*S*S) q
  else
    difference (2*a) (2*d+S*S) q + difference (2*d) (2*a+S*S) p

def packed (n x y c l r : ℕ) (mid side : Bool) : Form :=
  moved n x l r mid side + contact n y c l r mid

noncomputable section
set_option maxHeartbeats 1200000
variable {b : Band} {n x y c l r : ℕ}

private theorem difference_ok {w : Form} {f : ℕ → ℝ}
    (hw : Realizes n w f) (a d : ℕ) :
    Realizes n (difference a d w) (fun i => ((a:ℝ)-d)*f i) := by
  unfold difference
  split
  · rename_i h
    refine (hw.scale (a-d)).transform ?_
    intro i _
    rw [Nat.cast_sub h]
  · rename_i h
    refine (hw.scale (d-a)).neg.transform ?_
    intro i _
    rw [Nat.cast_sub (le_of_not_ge h)]
    ring

private theorem sample (hx : b.shape x = true) (d : ℕ)
    (hd : d+n ≤ b.len+b.offset) (f : ℕ → ℤ)
    (hf : ∀ i : ℕ, (i:ℤ)+d-b.offset = f i) :
    Realizes n (row n x d) (fun i => b.profile x (f i)) := by
  refine (row_ok n x d).transform ?_
  intro i hi
  have e := Band.at_index hx (show i+d ≤ b.len+b.offset by omega)
  rw [Nat.cast_add,hf] at e
  exact e.symm

private theorem moved_ok (hx : b.shape x = true) (hl : 2 ≤ l)
    (h : l+n+1 ≤ b.len+b.offset) (hr : r ≤ S)
    (mid side : Bool) (u : mid = false → side = false) :
    Realizes n (moved n x l r mid side) (fun i => 2*(S:ℝ)^2 *
      (if mid then middleV (b.profile x) ((i:ℤ)+l-b.offset) ((r:ℝ)/S) side
       else leftV (b.profile x) ((i:ℤ)+l-b.offset) ((r:ℝ)/S))) := by
  have a := sample (n:=n) hx (l-2) (by omega)
    (fun i => (i:ℤ)+l-b.offset-1-1) (by intro i; dsimp only; omega)
  have p := sample (n:=n) hx (l-1) (by omega)
    (fun i => (i:ℤ)+l-b.offset-1) (by intro i; dsimp only; omega)
  have q := sample (n:=n) hx l (by omega)
    (fun i => (i:ℤ)+l-b.offset) (fun _ => rfl)
  have d := sample (n:=n) hx (l+1) (by omega)
    (fun i => (i:ℤ)+l-b.offset+1) (by intro i; dsimp only; omega)
  let z := S-r
  generalize ht : (r:ℝ)/S = t
  have er : (r:ℝ) = S*t := by rw [←ht,mul_div_cancel₀ _ S_pos.ne']
  have ez : (z:ℝ) = S*(1-t) := by
    unfold z
    rw [Nat.cast_sub hr,er]
    ring
  cases mid
  · rw [u rfl]
    refine (((a.scale (r*r)).add (p.scale (S*S+2*r*z))).add (q.scale (z*z))).transform ?_
    intro i _
    simp only [Bool.false_eq_true,if_false,leftV,piece,quad,sub_add_cancel,
      Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er,ez]
    ring
  cases side
  · refine (((p.scale (2*r*(S+z))).add (q.scale (z*(S+z)))).sub (a.scale (r*z))).transform ?_
    intro i _
    simp only [if_true,Bool.false_eq_true,if_false,middleV,leftV,piece,quad,grad,inc,
      sub_add_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er,ez]
    ring
  · refine (((p.scale (r*(S+r))).add (q.scale (2*z*(S+r)))).sub (d.scale (r*z))).transform ?_
    intro i _
    simp only [if_true,middleV,leftV,piece,quad,grad,inc,add_sub_cancel,
      Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er,ez]
    ring

private theorem contact_ok (hy : b.shape y = true) (hc : 2 ≤ c)
    (h : c+n+1 ≤ b.len+b.offset) (l r : ℕ) (mid : Bool) :
    Realizes n (contact n y c l r mid) (fun i => 2*(S:ℝ)^2 *
      (((c:ℝ)-l+(r:ℝ)/S)*speedAt (b.profile y) ((i:ℤ)+c-b.offset) mid -
        controlAt (b.profile y) ((i:ℤ)+c-b.offset) mid)) := by
  have p := sample (n:=n) hy (c-1) (by omega)
    (fun i => (i:ℤ)+c-b.offset-1) (by intro i; dsimp only; omega)
  have q := sample (n:=n) hy c (by omega)
    (fun i => (i:ℤ)+c-b.offset) (fun _ => rfl)
  have w := sample (n:=n) hy (c+1) (by omega)
    (fun i => (i:ℤ)+c-b.offset+1) (by intro i; dsimp only; omega)
  let a := (c*S+r)*S
  let d := l*S*S
  generalize ht : (r:ℝ)/S = t
  have er : (r:ℝ) = S*t := by rw [←ht,mul_div_cancel₀ _ S_pos.ne']
  cases mid
  · refine ((difference_ok q (2*a) (2*d+S*S)).add
      (difference_ok p (2*d) (2*a+S*S))).transform ?_
    intro i _
    simp only [speedAt,Channel.controlAt,Bool.false_eq_true,if_false,a,d,
      Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er]
    ring
  · refine ((difference_ok (w.sub p) a d).sub (q.scale (2*S*S))).transform ?_
    intro i _
    simp only [speedAt,Channel.controlAt,if_true,a,d,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,er]
    ring

/-- An exact lane-wise identity for either sign of the shift. Both
representations of an integer shift (r = 0 and r = S) are valid. -/
theorem packed_ok (hx : b.shape x = true) (hy : b.shape y = true)
    (hc : 2 ≤ c) (hl : 2 ≤ l) (h : max c l + n + 1 ≤ b.len + b.offset) (hr : r ≤ S)
    (mid side : Bool) (u : mid = false → side = false) :
    Realizes n (packed n x y c l r mid side) (fun i => 2*(S:ℝ)^2 *
      ex (b.profile x) (b.profile y) ((i:ℤ)+c-b.offset) ((c:ℤ)-l)
        ((c:ℝ)-l+(r:ℝ)/S) mid side) := by
  refine ((moved_ok (n:=n) hx hl (by omega) hr mid side u).add
    (contact_ok (n:=n) hy hc (by omega) l r mid)).transform ?_
  intro i _
  rw [ex,show (i:ℤ)+c-b.offset-(c-l) = (i:ℤ)+l-b.offset by omega,
    show (c:ℝ)-l+(r:ℝ)/S-((c:ℤ)-l:ℤ) = (r:ℝ)/S by push_cast; ring]
  ring

end
end Prophet58.Support
