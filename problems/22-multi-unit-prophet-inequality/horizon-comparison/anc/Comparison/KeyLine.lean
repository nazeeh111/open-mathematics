import Comparison.LagJump
import Comparison.EnvelopeTime
import Comparison.Time

/-! One line segment for the gate and one interval of spatial positions.
All tests are at two times even when the interval contains many steps. -/
namespace Prophet58.Support.Delay

open Channel Set Segment
structure Block where
  data : SliceData
  panel : Panel
  first : Gate
  last : Gate

def Block.good (s : Block) (a : Angle) (k h c i u : ℕ) (p : Rate) : Bool :=
  let q := s.panel
  let z := s.data
  z.shapes a.band u && z.admissible a.band u p &&
  q.test a (k+1) u z && decide (a.finish ≤ q.cells) &&
  s.first.check a.B c i h a.band.offset q.fromPos &&
  s.last.check a.B c (i+z.n) h a.band.offset q.toPos &&
  decide (c < i*S ∨ S ≤ s.last.jump)

noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 5400

def tick (a : Angle) (m : ℕ) := (a.B:ℝ)/((m:ℝ)+2)

def loc (a : Angle) (h b m : ℕ) (w : ℝ) :=
  a.center + h/(S:ℝ)*(feedback m w-b)

variable {a : Angle} {h c i m b k u : ℕ} {p : Rate} {s : Block}
   {t w X x d l : ℝ}

theorem shifted (g : Grid a h) (y : waitOK a h c = true)
    (bp : 0 < a.B) (H : a.B ≤ m+2) (v : 0 < loc a h b m w)
    (hw : feedback m w=((m:ℝ)+1)*X) (hx : 0 ≤ X) :
    tick a m *((b:ℝ)+1)-c/(S:ℝ) ≤ a.B*X := by
  have sp := S_pos
  have hp := g.scale
  have wait : a.center+h/(S:ℝ) ≤ h/(S:ℝ)*(c/(S:ℝ)) := by
    have e := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true y)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at e
    apply le_of_mul_le_mul_right _ (mul_pos sp sp)
    unfold Angle.center
    rw [add_mul,div_mul_div_comm,div_mul_cancel₀ _ (mul_pos sp sp).ne',← mul_assoc
      ((h:ℝ)/S),div_mul_cancel₀ _ sp.ne']
    linarith only [e]
  have j : (b:ℝ)+1-((m:ℝ)+2)*X ≤ c/(S:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    unfold loc at v
    rw [hw] at v
    linarith only [wait,v,mul_nonneg hp.le hx]
  have e0 : tick a m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast H)
  have e1 : 0 < tick a m := by unfold tick; positivity
  have y0 := (mul_le_mul_of_nonneg_left j e1.le).trans
    (mul_le_of_le_one_left (by positivity) e0)
  rw [mul_sub,← mul_assoc (tick a m),
    show tick a m*((m:ℝ)+2)=a.B by unfold tick;exact div_mul_cancel₀ _ (by positivity)] at y0
  linarith only [y0]

theorem Block.guard (v : s.good a k h c i u p = true)
    (g : Grid a h) (y : waitOK a h c = true) (bp : 0 < a.B)
    (H : a.B ≤ m+2) (ht : t ∈ Icc (0:ℝ) 1)
    (e : tick a m*((b:ℝ)+1)=(i:ℝ)+s.data.n*t)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) (vx : 0 < loc a h b m w) :
    h/(S:ℝ)*(1+feedback m w-w) ≤ s.panel.amount a.band t := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨_,lo⟩,hi⟩,seam⟩ := v
  obtain ⟨z,hz,l,r⟩ := Pair.chart m wl wh
  have x := pow_nonneg hz.1 (m+2)
  have f := shifted g y bp H vx r x
  rw [e] at f
  have u := (Channel.exp_step (m:=m) hz.1).trans
    (Gate.interpolate lo hi seam bp ht ⟨x,pow_le_one₀ hz.1 hz.2⟩ f)
  have a0 := Curve.avg_le ht.1 ht.2 (Gate.dominates lo) (Gate.dominates hi)
  rw [r,l]
  refine (mul_le_mul_of_nonneg_left u g.scale.le).trans (le_trans ?_ a0)
  unfold Curve.avg
  exact le_of_eq (by ring)

theorem SliceData.outer {z : SliceData} (a : Angle) (u : ℕ)
    (hp : 0 ≤ d) (hu : d ≤ a.tail) (hx : x ≤ 0 ∨ (a.finish:ℝ) ≤ x) :
    remCost (k+1) (z.along a.band u t) x d l=0 := by
  simp only [remCost,SliceData.along,Curve.Level.path,Curve.Level.affine,Curve.avg,
    Span.tail_line a u hp hu hx,Span.tail_line a z.mid hp hu hx,
    Span.tail_line a z.last hp hu hx]
  ring

theorem Block.pay (v : s.good a k h c i u p = true)
    (g : Grid a h) (y : waitOK a h c = true) (bp : 0 < a.B)
    (H : a.B ≤ m+2) (ht : t ∈ Icc (0:ℝ) 1)
    (e : tick a m*((b:ℝ)+1)=(i:ℝ)+s.data.n*t)
    (wl : 0 ≤ w) (wh : w ≤ (m:ℝ)+2) :
    let x := loc a h b m w
    ∃ d, h/(S:ℝ)*(1+feedback m w-w) ≤ d ∧ ∀ l : ℝ, 0 ≤ l →
      remCost (k+1) (s.data.along a.band u t) x d l ≤
        s.data.pay a t x + a.low.amount a.band*l^(a.low.deg+1) := by
  intro x
  have q := v
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨sh,_⟩,ok⟩,endPos⟩,_⟩,_⟩,_⟩ := q
  by_cases out : x ≤ 0 ∨ (a.finish:ℝ) ≤ x
  · have u0 := jump_bound (L:=m+1) (g:=S) (b0:=0) (by simp [jumpOK]) le_rfl wl wh (Or.inl le_rfl)
    rw [div_self S_pos.ne'] at u0
    have top := (mul_le_of_le_one_right g.scale.le u0).trans g.tail
    refine ⟨_,le_rfl,fun l hl => ?_⟩
    rw [SliceData.outer a u (mul_nonneg g.scale.le (Pair.jump wl wh)) top out]
    simp only [SliceData.shapes,Bool.and_eq_true] at sh
    have lv := Rate.positive sh.1.2 x
    have rv := Rate.positive sh.2 x
    have f := ht.1
    have z1 := sub_nonneg.mpr ht.2
    unfold SliceData.pay Curve.avg Tariffs.amount Band.scaleX weight
    positivity
  push_neg at out
  refine ⟨_,Block.guard v g y bp H ht e wl wh out.1,fun l hl => ?_⟩
  have r := s.panel.local_bound ok sh g.tariff g.space ht hl out.1
    (out.2.le.trans (Nat.cast_le.mpr endPos))
  rw [Nat.cast_succ] at r
  exact r

end
end Prophet58.Support.Delay
