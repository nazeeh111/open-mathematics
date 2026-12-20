import Prophet58.ChannelVertex
import Prophet58.ChannelOutside

/-! Interpolation of all the inequalities on one spatial cell.
There are four time coefficients, indexed from zero. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1600000

theorem tri_mono {j : ℕ} (hj : j ≤ 3) {a b c d : ℝ}
    (ha : a ≤ b) (hb : c ≤ d) :
    tri j a c ≤ tri j b d := by
  unfold tri
  have h : 0 ≤ 3-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj)
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ha h) (mul_le_mul_of_nonneg_left hb (by positivity)))
      (by norm_num)

theorem tri_lift (a b c d e f t : ℝ) (j : ℕ) :
    tri j (quad a b c t) (quad d e f t) =
      quad (tri j a d) (tri j b e) (tri j c f) t := by
  unfold tri quad
  ring

theorem mul_lift (a b c d t : ℝ) :
    a*quad b c d t = quad (a*b) (a*c) (a*d) t := by unfold quad;ring

theorem add_lift (a b c d t : ℝ) :
    quad a b c t+d = quad (a+d) (b+d) (c+d) t := by unfold quad;ring

theorem sub_lift (a b c d e f t : ℝ) :
    quad a b c t - quad d e f t = quad (a-d) (b-e) (c-f) t := by unfold quad;ring

namespace Band
variable {b : Band} {s : Slab} {e : Bound} {i j : ℕ} {t w : ℝ}

def localD (b : Band) (s : Slab) (j : ℕ) (x : ℝ) :=
  let f := fun z => heightAt (b.profile z) x
  2*(T:ℝ)/s.width * tri j (f s.b-f s.a) (f s.c-f s.b)

def localQ (b : Band) (s : Slab) (e : Bound) (j : ℕ) (x : ℝ) :=
  b.ratio*e.k * tri j (remainder (b.profile (lowerRow s j)) x (shift e.left))
    (remainder (b.profile (upperRow s j)) x (shift e.right))

theorem D_interp (b : Band) (s : Slab) (j i : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    b.localD s j (i+t) = quad (b.cellD s j false i)
      (b.cellD s j true i) (b.cellD s j false (i+1)) t := by
  have hh (z : ℕ) : heightAt (b.profile z) ((i:ℝ)+t) = piece (b.profile z) i t := by
    simpa only [Int.cast_natCast] using (on_cell (b.profile z) (i:ℤ) ht).1
  simp only [localD,cellD,hh,express_piece,sub_lift,tri_lift,mul_lift,
    Nat.cast_add,Nat.cast_one]

theorem Q_interp (b : Band) (s : Slab) (e : Bound) (hj : j ≤ 3) (i : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ l r, b.localQ s e j (i+t) ≤ quad (b.cellQ s e j false false false i)
      (b.cellQ s e j true l r i) (b.cellQ s e j false false false (i+1)) t := by
  obtain ⟨l,a⟩ := remainder_bound (b.profile (lowerRow s j)) (i:ℤ) (block e.left)
    (show shift e.left-block e.left ∈ Icc (0:ℝ) 1 from frac_range _) ht
  obtain ⟨r,c⟩ := remainder_bound (b.profile (upperRow s j)) (i:ℤ) (block e.right)
    (show shift e.right-block e.right ∈ Icc (0:ℝ) 1 from frac_range _) ht
  rw [Int.cast_natCast] at a c
  have h : 0 ≤ b.ratio*(e.k:ℝ) := by unfold ratio;positivity
  refine ⟨l,r, (mul_le_mul_of_nonneg_left (tri_mono hj a c) h).trans_eq ?_⟩
  simp only [cellQ,valueQ,tri_lift,mul_lift,Nat.cast_add,Nat.cast_one]

theorem spatial {m : Meta} (a : slopeTest m.j m.mu m.rates = true)
    (hx : 0 < m.zone.scaleX) (hd : 0 < (m.zone.denom:ℝ))
    (h : m.zone.Base s) (f : m.zone.Limits e)
    (ok : m.zone.panel s e (lines m.rates) largest = true)
    (hj : j ≤ 3) (hi : i+1 < m.zone.len) (ht : t ∈ Icc (0:ℝ) 1)
    (hw : 0 ≤ w) :
    w*m.zone.localQ s e j (i+t) ≤ m.zone.localD s j (i+t) + power m w := by
  obtain ⟨l,r,g⟩ := Q_interp m.zone s e hj i ht
  have p : i < m.zone.len := by omega
  refine (mul_le_mul_of_nonneg_left g hw).trans ?_
  rw [D_interp m.zone s j i ht, mul_lift,add_lift]
  exact quad_mono ht
    (vertex_bound a hx hd h f ok hj p (fun _ => rfl) (fun _ => rfl) hw)
    (vertex_bound a hx hd h f ok hj p (by simp) (by simp) hw)
    (vertex_bound a hx hd h f ok hj hi (fun _ => rfl) (fun _ => rfl) hw)

end Band
end
end Prophet58.Channel
