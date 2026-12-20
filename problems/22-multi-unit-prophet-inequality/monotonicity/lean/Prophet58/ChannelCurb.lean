import Prophet58.ChannelTime
import Prophet58.ChannelRange

/-! A simultaneous comparison at every capacity in a band. The
inequality on the tails follows from the affine extensions. -/
namespace Prophet58.Channel
noncomputable section
open Set Form
set_option maxHeartbeats 1600000

structure Legal (m : Meta) (u : Stage) (v : Step) : Prop where
  start : u.allowed m.task = true
  stop : v.dest.allowed m.task = true
  next : u.tick < v.dest.tick
  rises : v.rise ≤ v.endRise
  seam : 800*(1+2*m.cap) ≤ u.tick ∨ v.dest.jump = S
  rows : m.zone.Base (Step.slab u v)
  variation : le m.zone.len (Step.stop m.zone u v) (Step.start m.zone u v) = true
  low : m.zone.panel (Step.slab u v) ⟨u.lo,v.dest.lo,m.zone.low⟩
    (lines m.rates) largest = true
  high : m.zone.panel (Step.slab u v) ⟨u.hi,v.dest.hi,m.zone.high⟩
    (lines m.rates) largest = true

variable {m : Meta} {u : Stage} {v : Step} {k : ℕ} {x t w f g : ℝ}

theorem legal (a : u.allowed m.task = true) (b : m.zone.shape u.knots = true)
    (h : Step.test m.task u v = true)
    (r : 800*(1+2*m.cap) ≤ u.tick ∨ v.dest.jump = S) :
    Legal m u v := by
  simp only [Step.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨lt,s⟩,l⟩,j⟩,e⟩,p⟩,q⟩,var⟩,low⟩,high⟩ := h
  exact ⟨a,l,lt,s,r,
    ⟨b,j,e,by unfold Band.len;omega,Nat.sub_pos_of_lt lt,p,q⟩,var,low,high⟩

theorem power_nonneg (m : Meta) (h : 0 ≤ w) : 0 ≤ power m w :=
  mul_nonneg (by unfold Band.scaleX;positivity)
    (mul_nonneg (weight_nn _) (pow_nonneg h _))

theorem cancel_mesh {a b c : ℝ} (hp : 0 < k)
    (h : w*(a*(k:ℝ))*b ≤ c) : a*w*b ≤ (mesh k)^2*c := by
  have l := mul_le_mul_of_nonneg_left h (sq_nonneg (mesh k))
  calc
    _ = ((k:ℝ)*(mesh k)^2)*(a*w*b) := by rw [mesh_sq hp,one_mul]
    _ = (mesh k)^2*(w*(a*k)*b) := by ring
    _ ≤ _ := l

def room (m : Meta) (u : Stage) (v : Step) (t x w : ℝ) :=
  heightAt (m.zone.speedTime (Step.slab u v) t) x + power m w

theorem Legal.inner_control (h : Good m) (p : Legal m u v)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (l : 0 < x) (r : x < (m.zone.len:ℝ)-1)
    (hg : 0 ≤ g)
    (hs : Slow m.cap ((1-t)*time u+t*time v.dest) g) :
    w * remainder (m.zone.atTime (Step.slab u v) t) x
      (mesh k*((m.zone.R:ℝ)*g)) ≤ (mesh k)^2 * room m u v t x w := by
  obtain ⟨i,ie,y,hy,rfl⟩ := cover_index l r
  let z := (1-t)*cut m u + t*cut m v.dest
  have a := allowed_limits h p.start
  have b := allowed_limits h p.stop
  have e : 0 < m.zone.low := (show 0 < 5 by decide).trans_le h.lo
  have j := e.trans_le h.order
  have d := e.trans_le lo
  have le : (m.zone.R:ℝ)*g ≤ z := by
    unfold z cut
    have c := mix_gate p.start p.stop p.next p.seam hs ht
    exact (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg m.zone.R)).trans_eq (by ring)
  have lz : 0 ≤ z := (mul_nonneg (Nat.cast_nonneg _) hg).trans le
  have nn := add_nonneg (p.rows.speed ht (i+y)) (power_nonneg m hw)
  have first := Band.inner_step (e:=⟨u.hi,v.dest.hi,m.zone.high⟩) h.slope h.scale h.den
    p.rows ⟨a.2.1,b.2.1⟩ p.high ie hy ht (mul_nonneg (mesh_pos j).le lz)
    (between_shifts ht a.2.2.2 b.2.2.2) hw
  have last := Band.inner_step (e:=⟨u.lo,v.dest.lo,m.zone.low⟩) h.slope h.scale h.den
    p.rows ⟨a.1,b.1⟩ p.low ie hy ht (mul_nonneg (mesh_pos e).le lz)
    (between_shifts ht a.2.2.1 b.2.2.1) hw
  have b₀ := cancel_mesh (a:=m.zone.ratio) j first
  have b₁ := cancel_mesh (a:=m.zone.ratio) e last
  rw [ratio_eq h] at b₀ b₁
  exact squeeze (p.rows.bent ht) hw nn lz
    (mesh_pos j) (mesh_pos e) (mesh_le d hi) (mesh_le e lo)
    ⟨mul_nonneg (mesh_pos d).le (mul_nonneg (Nat.cast_nonneg _) hg),
      mul_le_mul_of_nonneg_left le (mesh_pos d).le⟩ b₀ b₁

theorem Legal.control (h : Good m) (p : Legal m u v)
    (lo : m.zone.low ≤ k) (hi : k ≤ m.zone.high)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (hg : g ∈ Icc (0:ℝ) 1)
    (hs : 0 < x → Slow m.cap ((1-t)*time u+t*time v.dest) g) :
    w * remainder (m.zone.atTime (Step.slab u v) t) x
      (mesh k*((m.zone.R:ℝ)*g)) ≤ (mesh k)^2 * room m u v t x w := by
  by_cases inside : 0 < x ∧ x < (m.zone.len:ℝ)-1
  · exact p.inner_control h lo hi ht hw inside.1 inside.2 hg.1 (hs inside.1)
  have hp := h.lo.trans lo
  have hz := (mesh_pos ((show 0 < 5 by decide).trans_le hp)).le
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m.zone.R) hg.1
  have b : mesh k*((m.zone.R:ℝ)*g) ≤ (m.zone.R:ℝ)/2 := by
    have u := mul_le_mul_of_nonneg_left hg.2 (Nat.cast_nonneg (α:=ℝ) m.zone.R)
    linarith only [u,mul_le_mul_of_nonneg_right (mesh_small hp) a]
  have out : x ≤ 0 ∨ (m.zone.len:ℝ)-1 ≤ x := by
    by_cases hx : 0 < x
    · exact Or.inr (le_of_not_gt (fun l => inside ⟨hx,l⟩))
    · exact Or.inl (le_of_not_gt hx)
  have c := fun n => m.zone.outside n (mul_nonneg hz a) b out
  rw [Band.atTime,bezier_Q,c,c,c,quad_constant,mul_zero]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (p.rows.speed ht x) (power_nonneg _ hw))

end
end Prophet58.Channel
