import Comparison.Tile
import Prophet58.ChannelOutside

/-! A row of the table compares two successive pass counts.  Each
tile starts at or before the endpoint certified so far.  The tails
need no tiles because the splines have identical slopes there. -/
namespace Prophet58.Support
open Channel Channel.Form
namespace Row

def finish (r : Region) : ℕ := 2*r.band.J+1+(r.band.offset-3)

def cover (r : Region) (p : Tariffs) (b u v : ℕ) : ℕ → ℕ → List Tile → Bool
  | c,f,[] => decide ((finish r + r.band.offset)*S + f ≤ c*S)
  | c,f,a::as =>
    decide (a.block.right.l*S + f ≤ c*S + a.block.right.r ∧ 1 ≤ a.block.n) &&
    a.valid r p b u v &&
    cover r p b u v (a.block.right.l+a.block.n) a.block.right.r as

def tails (r : Region) (u v : ℕ) : Bool :=
  let e := r.band.offset
  let d := 2*r.band.J+e
  decide (entry u e ≤ entry v e ∧ entry u d ≤ entry v d) &&
  r.shiftTest (e-3) 0 0 0 S r.band.low

def ok (r : Region) (p : Tariffs) (b u v : ℕ) (as : List Tile) : Bool :=
  tails r u v && cover r p b u v r.band.offset 0 as

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {r : Region} {p : Tariffs} {b u v c f k m : ℕ} {as : List Tile} {x w : ℝ}

theorem covered (h : cover r p b u v c f as = true) (lo : r.left c f ≤ x)
    (hi : x < finish r) :
    ∃ a : Tile, a.valid r p b u v = true ∧ 0 < a.block.n ∧
      a.start r ≤ x ∧ x ≤ a.start r + a.block.n := by
  have sp := S_pos
  induction as generalizing c f with
  | nil =>
    simp only [cover,decide_eq_true_eq] at h
    have j := (Nat.cast_le (α:=ℝ)).mpr h
    simp only [Nat.cast_add,Nat.cast_mul] at j
    have y : (finish r:ℝ) ≤ r.left c f := by
      unfold Region.left
      apply le_of_mul_le_mul_right _ sp
      rw [sub_mul,div_mul_cancel₀ _ sp.ne']
      linarith only [j]
    exact (not_le_of_gt hi (y.trans lo)).elim
  | cons a as ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨edge,n⟩,e⟩,g⟩ := h
    have s : a.start r ≤ r.left c f := by
      have j := (Nat.cast_le (α:=ℝ)).mpr edge
      simp only [Nat.cast_add,Nat.cast_mul] at j
      unfold Tile.start Region.left
      apply le_of_mul_le_mul_right _ sp
      rw [sub_mul,sub_mul _ (f/(S:ℝ)),div_mul_cancel₀ _ sp.ne',div_mul_cancel₀ _ sp.ne']
      linarith only [j]
    rcases le_total x (a.start r + a.block.n) with z|z
    · exact ⟨a,e,n,s.trans lo,z⟩
    apply ih g
    unfold Tile.start at z
    unfold Region.left at z ⊢
    rw [Nat.cast_add]
    linarith only [z]

theorem sides (h : tails r u v = true) (reg : r.ready = true)
    (kl : r.band.low ≤ k) (mu : m+2 ≤ r.L+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) (hv : r.band.shape v = true)
    (out : x ≤ 0 ∨ (finish r:ℝ) ≤ x) :
    Test k (m+2) (p.amount r.band) p.deg
      (heightAt (r.band.profile u)) (heightAt (r.band.profile v)) x
      (r.stride k * (1+feedback m w-w)) := by
  have t : 0 ≤ p.amount r.band := by unfold Tariffs.amount Band.scaleX weight; positivity
  simp only [tails,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨l,d⟩,a⟩ := h
  obtain ⟨s,_,_,_,y,_,_⟩ := Region.specifications reg
  have ll : 0 < r.band.low := by omega
  have kp := ll.trans_le kl
  have sp := r.stride_pos reg kp
  let z := r.stride k * (1+feedback m w-w)
  have zp : 0 ≤ z := mul_nonneg sp.le (Pair.jump wl wh)
  have zh : z ≤ ((r.band.offset-3:ℕ):ℝ) := by
    have e := Region.shift_sound reg ll a
    have sg := S_pos.ne'
    simp only [div_self sg,Nat.cast_zero,zero_div,sub_zero,add_zero,mul_one,Region.step] at e
    have g := jump_bound (L:=r.L) (b0:=0) (g:=S) (by simp [jumpOK]) mu wl wh (Or.inl le_rfl)
    rw [div_self sg] at g
    have f := div_pos (show 0 < (r.anchor:ℝ) from Nat.cast_pos.mpr y) S_pos
    have j : r.stride k ≤ r.stride r.band.low :=
      mul_le_mul_of_nonneg_left (unitStep_antitone (m:=(r.B:ℝ)) f
        ((Nat.cast_pos (α:=ℝ)).mpr ll) (Nat.cast_le.mpr kl)) (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_right sp.le g).trans (j.trans e)
  refine on_spline (Band.convex hv) x ?_
  intro a0 g
  have t' := mul_nonneg t (pow_nonneg g (p.deg+1))
  change _ + _ * (heightAt _ (x-z) - (_ + (x-z-x)*_)) ≤ _
  rcases out with e|e
  · rw [(r.band.low_tail u e).1,(r.band.low_tail v e).1,(r.band.low_tail v e).2,
      (r.band.low_tail v (show x-z ≤ 0 by linarith only [zp,e])).1]
    have l' : Band.valAt u r.band.offset ≤ Band.valAt v r.band.offset := Nat.cast_le.mpr l
    simp only [mul_zero,add_zero,sub_self]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr l')).trans t'
  have j : ((2*r.band.J:ℕ):ℝ)+1 ≤ x-z := by
    simp only [finish,Nat.cast_add,Nat.cast_one] at e
    linarith only [e,zh]
  have i : ((2*r.band.J:ℕ):ℝ)+1 ≤ x := by linarith only [j,zp]
  rw [(r.band.high_tail u i).1,(r.band.high_tail v i).1,(r.band.high_tail v i).2,
    (r.band.high_tail v j).1]
  have d' : Band.valAt u (2*r.band.J+r.band.offset) ≤ Band.valAt v (2*r.band.J+r.band.offset) :=
    Nat.cast_le.mpr d
  linarith only [t',mul_le_mul_of_nonneg_left d' (show 0 ≤ (m:ℝ)+2 by positivity)]

theorem step (hu : r.band.shape u = true) (hv : r.band.shape v = true)
    (p₀ : p.valid = true) (reg : r.ready = true) (h : ok r p b u v as = true)
    (kl : r.band.low ≤ k) (ku : k ≤ r.band.high)
    (ml : r.B ≤ m+2) (mu : m+2 ≤ r.L+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (atx : x = r.center + r.stride k * (feedback m w - b)) :
    ∃ z, r.stride k * (1+feedback m w-w) ≤ z ∧
      Test k (m+2) (p.amount r.band) p.deg
        (heightAt (r.band.profile u)) (heightAt (r.band.profile v)) x z := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨t,d⟩ := h
  by_cases e : x ≤ 0 ∨ (finish r:ℝ) ≤ x
  · exact ⟨_,le_rfl,sides t reg kl mu wl wh hv e⟩
  push_neg at e
  have f : r.left r.band.offset 0 ≤ x := by simpa [Region.left] using e.1.le
  obtain ⟨a,y,n,l,g⟩ := covered d f e.2
  exact Tile.both hu hv p₀ reg y n l g kl ku ml mu wl wh atx

end
end Row
end Prophet58.Support


