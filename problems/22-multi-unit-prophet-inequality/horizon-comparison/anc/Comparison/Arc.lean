import Comparison.Duo
import Comparison.Row

/-! Cover the possible pass positions, including the two unbounded
tails. Consecutive intervals may overlap. It suffices to check the
two ends of a selection range even for this coverage condition. -/
namespace Prophet58.Support.Arc
open Channel Channel.Form

structure Ends where
  l : Shift
  r : Shift

def beginAt (a : Angle) : Ends :=
  ⟨⟨a.band.offset,0⟩,⟨a.band.offset,0⟩⟩

def first (q : Duo) : Ends := ⟨q.r₀,q.r₁⟩

def plus (d : Shift) (n : ℕ) : Shift := ⟨d.l+n,d.r⟩
def last (q : Duo) : Ends := ⟨plus q.r₀ q.n,plus q.r₁ q.n⟩

def finish (a : Angle) : Ends :=
  let d : Shift := ⟨a.band.offset+a.finish,0⟩
  ⟨d,d⟩

def before (d e : Shift) : Prop := d.l*S+e.r ≤ e.l*S+d.r

def joined (d e : Ends) : Bool :=
  decide (d.l.l*S+e.l.r ≤ e.l.l*S+d.l.r ∧ d.r.l*S+e.r.r ≤ e.r.l*S+d.r.r)

def covers (a : Angle) (b u v : ℕ) : Ends → List Duo → Bool
  | cur, [] => joined (finish a) cur
  | cur, q::qs => joined (first q) cur && decide (1 ≤ q.n) &&
      q.valid a b u v && covers a b u v (last q) qs

def ok (a : Angle) (b u v : ℕ) (qs : List Duo) : Bool :=
  let z := a.band.offset
  decide (entry u z ≤ entry v z ∧ entry u (2*a.band.J+z) ≤ entry v (2*a.band.J+z)) &&
    covers a b u v (beginAt a) qs

noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {a : Angle} {b u v k m : ℕ} {t x z w : ℝ}
   {cur f : Ends} {qs : List Duo} {d e : Shift}

def atPos (a : Angle) (t : ℝ) (d : Ends) :=
  blend t (a.left d.l.l d.l.r) (a.left d.r.l d.r.r)

theorem shiftOrder (h : before d e) :
    a.left d.l d.r ≤ a.left e.l e.r := by
  have sp := S_pos
  unfold before at h
  have j := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_add,Nat.cast_mul] at j
  unfold Angle.left
  apply le_of_mul_le_mul_right _ sp
  rw [sub_mul,sub_mul _ (e.r/(S:ℝ)),div_mul_cancel₀ _ sp.ne',div_mul_cancel₀ _ sp.ne']
  linarith only [j]

theorem joined_sound (tl : 0 ≤ t) (th : t ≤ 1) (j : joined cur f = true) :
    atPos a t cur ≤ atPos a t f :=
  blend_mono tl th (shiftOrder (of_decide_eq_true j).1) (shiftOrder (of_decide_eq_true j).2)

theorem endValue (q : Duo) : atPos a t (last q) = q.start a t+q.n := by
  simp only [last,atPos,Duo.start,plus,Angle.left,blend,Nat.cast_add]
  ring

theorem covered (tl : 0 ≤ t) (th : t ≤ 1) (h : covers a b u v cur qs = true)
    (lo : atPos a t cur ≤ x) (hi : x < a.finish) :
    ∃ q : Duo, q.valid a b u v = true ∧ 0 < q.n ∧
      q.start a t ≤ x ∧ x ≤ q.start a t+q.n := by
  induction qs generalizing cur with
  | nil =>
    have j : atPos a t (finish a) ≤ x := (joined_sound tl th h).trans lo
    simp only [atPos,finish,blend_const,Angle.left,Nat.cast_add,Nat.cast_zero,zero_div,sub_zero] at j
    linarith only [j,hi]
  | cons q qs ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨j,n⟩,e⟩,g⟩ := h
    have l : q.start a t ≤ x := (joined_sound tl th j).trans lo
    rcases le_total x (q.start a t+q.n) with r|r
    · exact ⟨q,e,n,l,r⟩
    apply ih g
    rwa [endValue]

theorem outside (h : ok a b u v qs = true) (e : Angle.Chosen a k t)
    (hv : a.band.shape v = true)
    (zp : 0 ≤ z) (zh : z ≤ a.tail)
    (out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x) :
    Test k (m+2) (a.amount t) a.low.deg
      (heightAt (a.band.profile u)) (heightAt (a.band.profile v)) x z := by
  have tl := e.lo
  have tu := sub_nonneg.mpr e.hi
  have t0 : 0 ≤ a.amount t := by
    unfold Angle.amount blend Tariffs.amount Band.scaleX weight
    positivity
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨l,d⟩,_⟩ := h
  refine on_spline (Band.convex hv) x ?_
  intro a0 g
  have t' := mul_nonneg t0 (pow_nonneg g (a.low.deg+1))
  rcases out with y|y
  · rw [(a.band.low_tail u y).1,(a.band.low_tail v y).1,(a.band.low_tail v y).2,
      (a.band.low_tail v (show x-z ≤ 0 by linarith only [zp,y])).1]
    have l' : Band.valAt u a.band.offset ≤ Band.valAt v a.band.offset := Nat.cast_le.mpr l
    simp only [mul_zero,add_zero,sub_self]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr l')).trans t'
  have j : ((2*a.band.J:ℕ):ℝ)+1 ≤ x-z := by
    simp only [Angle.finish,Nat.cast_add,Nat.cast_one] at y
    linarith only [y,zh]
  have i : ((2*a.band.J:ℕ):ℝ)+1 ≤ x := by linarith only [j,zp]
  rw [(a.band.high_tail u i).1,(a.band.high_tail v i).1,(a.band.high_tail v i).2,
    (a.band.high_tail v j).1]
  have d' : Band.valAt u (2*a.band.J+a.band.offset) ≤ Band.valAt v (2*a.band.J+a.band.offset) :=
    Nat.cast_le.mpr d
  linarith only [t',mul_le_mul_of_nonneg_left d' (show 0 ≤ (m:ℝ)+2 by positivity)]

theorem step (h : ok a b u v qs = true) (e : Angle.Chosen a k t)
    (hu : a.band.shape u = true) (hv : a.band.shape v = true)
    (ml : a.B ≤ m+2) (mu : m+2 ≤ a.L+1)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2)
    (fx : x=a.center+a.stride k t*(feedback m w-b)) :
    ∃ z, a.stride k t*(1+feedback m w-w) ≤ z ∧
      Test k (m+2) (a.amount t) a.low.deg
      (heightAt (a.band.profile u)) (heightAt (a.band.profile v)) x z := by
  by_cases f : x ≤ 0 ∨ (a.finish:ℝ) ≤ x
  · have j := Pair.jump wl wh
    have g := jump_bound (L:=a.L) (b0:=0) (g:=S) (by simp [jumpOK]) mu wl wh (Or.inl le_rfl)
    rw [div_self S_pos.ne'] at g
    have y := e.bounds
    exact ⟨_,le_rfl,outside h e hv (mul_nonneg y.1.le j)
      ((mul_le_of_le_one_right y.1.le g).trans y.2) f⟩
  push_neg at f
  simp only [ok,Bool.and_eq_true] at h
  have g : atPos a t (beginAt a) ≤ x := by
    simpa [atPos,beginAt,Angle.left,blend_const] using f.1.le
  obtain ⟨q,v0,n,l,y⟩ := covered e.lo e.hi h.2 g f.2
  exact Duo.price e hu hv v0 n l y ml mu wl wh fx

end
end Prophet58.Support.Arc

