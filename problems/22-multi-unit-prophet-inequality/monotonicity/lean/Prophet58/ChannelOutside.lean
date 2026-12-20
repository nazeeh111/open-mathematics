import Prophet58.ChannelSamples
import Prophet58.ChannelTranslate

/-! The tails are affine. No estimate for the location of the walk
is used to truncate the space grid. -/
namespace Prophet58.Channel.Band
noncomputable section
open Set
set_option maxHeartbeats 1000000

variable {b : Band} {x : ℕ} {s t : ℝ}

theorem core_le (b : Band) (i : ℤ) : b.core i ≤ 2*b.J :=
  min_le_right _ _

theorem difference (b : Band) (x y : ℕ) (i : ℤ) :
    b.profile x i - b.profile y i =
    b.profile x (b.core i) - b.profile y (b.core i) := by
  rw [b.inner _ (b.core_le i),b.inner _ (b.core_le i)]
  unfold profile
  ring

theorem pos_height (h : b.shape x = true) (t : ℝ) :
    0 ≤ heightAt (b.profile x) t := by
  have e : inc (b.profile x) 0 = 0 := by
    rw [inc,b.left x le_rfl,b.left x (by norm_num),sub_self]
  have f := (convex h).line 0 le_rfl ((convex h) 0) t
  rw [e,zero_mul,add_zero,b.left x le_rfl] at f
  exact le_trans (Nat.cast_nonneg _) f

theorem linear_height (h : b.shape x = true) (t : ℝ) :
    (t-b.J-1/2)*U ≤ heightAt (b.profile x) t := by
  let i : ℤ := ((2*b.J:ℕ):ℤ)
  have a : inc (b.profile x) (i+1) = U := by
    rw [inc_succ,b.end_line x (show (2*b.J:ℕ) ≤ i+1 by unfold i;omega),
      b.end_line x (show (2*b.J:ℕ) ≤ i from le_rfl)]
    unfold i
    push_cast
    ring
  have r := (convex h).line i ((convex h) i) le_rfl t
  rw [a,b.end_line x (show (2*b.J:ℕ) ≤ i from le_rfl)] at r
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h
  have z := (Nat.cast_le (α:=ℝ)).mpr h.1.1.1
  unfold i valAt at r
  push_cast at z r
  linarith only [z,r]

theorem low_tail (b : Band) (x : ℕ) (h : t ≤ 0) :
    heightAt (b.profile x) t = valAt x b.offset ∧ slopeAt (b.profile x) t = 0 := by
  let i : ℤ := -⌊-t⌋-1
  have ip : 0 ≤ ⌊-t⌋ := Int.floor_nonneg.mpr (neg_nonneg.mpr h)
  have u : i+1 ≤ 0 := by unfold i;omega
  let v := t-i
  have e : v ∈ Icc (0:ℝ) 1 := by
    unfold v i
    push_cast
    constructor <;> linarith only [Int.floor_le (-t),Int.lt_floor_add_one (-t)]
  have a := on_cell (b.profile x) i e
  rw [show (i:ℝ)+v=t by unfold v;ring] at a
  rw [a.1,a.2,piece,grad,inc_succ,inc,b.left x (by omega : i-1 ≤ 0),
    b.left x (by omega : i ≤ 0),b.left x u]
  unfold quad
  constructor <;> ring

theorem high_tail (b : Band) (x : ℕ) (h : ((2*b.J:ℕ):ℝ)+1 ≤ t) :
    heightAt (b.profile x) t =
      valAt x (2*b.J+b.offset) + (t-((2*b.J:ℕ):ℝ)-1/2)*U ∧
        slopeAt (b.profile x) t = U := by
  let i := ⌊t⌋
  have hi : (2*b.J:ℕ) ≤ i-1 := by
    have d : ((2*b.J:ℕ):ℤ)+1 ≤ i := Int.le_floor.mpr (by push_cast at h ⊢;exact h)
    omega
  have p : t-(i:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by unfold i;linarith only [Int.lt_floor_add_one t]⟩
  have a := on_cell (b.profile x) i p
  rw [show (i:ℝ)+(t-i)=t by ring] at a
  rw [a.1,a.2,piece,grad,inc_succ,inc,b.end_line x hi,
    b.end_line x (by omega : (2*b.J:ℕ) ≤ i),
    b.end_line x (by omega : (2*b.J:ℕ) ≤ i+1)]
  unfold quad
  push_cast
  constructor <;> ring

theorem outside (b : Band) (x : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ (b.R:ℝ)/2)
    (h : t ≤ 0 ∨ (b.len:ℝ)-1 ≤ t) :
    remainder (b.profile x) t z = 0 := by
  unfold remainder
  rcases h with low|high
  · rw [(b.low_tail x low).1,(b.low_tail x low).2,
      (b.low_tail x (show t-z ≤ 0 by linarith only [low,hz])).1]
    ring
  · have a : (b.R:ℝ)+2*↑(2*b.J:ℕ)+4 ≤ 2*b.len := by
      exact_mod_cast (show b.R+2*(2*b.J)+4 ≤ 2*b.len by unfold len;omega)
    have l : ((2*b.J:ℕ):ℝ)+1 ≤ t-z := by linarith only [high,hu,a]
    have r : ((2*b.J:ℕ):ℝ)+1 ≤ t := by linarith only [l,hz]
    rw [(b.high_tail x r).1,(b.high_tail x r).2,(b.high_tail x l).1]
    ring

end
end Prophet58.Channel.Band
