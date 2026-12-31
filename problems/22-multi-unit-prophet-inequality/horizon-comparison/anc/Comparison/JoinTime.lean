import Comparison.Buffer
import Comparison.KeyLine

/-! Join two pieces at an integer clock reading. Every increment in
the comparison has width at most one. A lower bound at the junction
covers the portion of the increment in the earlier piece. -/
namespace Prophet58.Support.Delay
open Channel Curve.Level Set Segment
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 4600

def splice (F : ℝ → Curve.Level) (a : Angle) (z : SliceData) (u i : ℕ)
    (x : ℝ) := if x ≤ i then F x else z.along a.band u ((x-i)/z.n)

def goodOn (F : ℝ → Curve.Level) (i : ℕ) :=
  ∀ x : ℝ, x ∈ Icc (0:ℝ) i → safe (F x)

def previous (F : ℝ → Curve.Level) (a : Angle) (i : ℕ) (r : Rate) :=
  ∀ h x : ℝ, 0 ≤ h → h ≤ 1 → h ≤ i →
    h*r.value a.band x ≤ (F i).height x - (F ((i:ℝ)-h)).height x

variable {a : Angle} {i h k c m u b : ℕ} {p : Rate} {s : Block}
    {F : ℝ → Curve.Level} {z : SliceData} {t x h' y : ℝ}

theorem phase_zero (z : SliceData) (b : Band) (u : ℕ) :
    z.along b u 0 = Products.level b u := Curve.Level.zero _ _ _

theorem phase_one (z : SliceData) (b : Band) (u : ℕ) :
    z.along b u 1 = Products.level b z.last := Curve.Level.one _ _ _

theorem phase_value (z : SliceData) (b : Band) (u : ℕ) (t x : ℝ) :
    (z.along b u t).height x =
      Curve.quad t (H b u x) (H b z.mid x) (H b z.last x) := by
  rfl

theorem splice_left (z : SliceData) (u : ℕ) (a : Angle) (F : ℝ → Curve.Level)
    (hx : x ≤ i) : splice F a z u i x = F x := if_pos hx

theorem splice_right (z : SliceData) (e : F i = Products.level a.band u)
    (hx : (i:ℝ) ≤ x) : splice F a z u i x = z.along a.band u ((x-i)/z.n) := by
  rcases hx.eq_or_lt with j|j
  · rw [← j,splice_left _ _ _ _ le_rfl,e,sub_self,zero_div,phase_zero]
  exact if_neg (not_le_of_gt j)

theorem splice_at (e : F i = Products.level a.band u)
    (hn : 1 ≤ (z.n:ℝ)) : splice F a z u i (↑(i+z.n:ℕ)) = Products.level a.band z.last := by
  rw [Nat.cast_add,splice_right _ e (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    add_sub_cancel_left,div_self (by linarith only [hn]),phase_one]

theorem splice_good (e : F i = Products.level a.band u)
    (g : goodOn F i) (sh : z.shapes a.band u = true) (hn : 1 ≤ (z.n:ℝ)) :
    goodOn (splice F a z u i) (i+z.n) := by
  intro x hx
  rcases le_total x (i:ℝ) with l|l
  · rw [splice_left _ _ _ _ l]
    exact g _ ⟨hx.1,l⟩
  rw [splice_right _ e l]
  have v := hx.2
  rw [Nat.cast_add] at v
  exact SliceData.safe sh ⟨div_nonneg (sub_nonneg.mpr l) (Nat.cast_nonneg _),
    (div_le_one (by linarith only [hn])).mpr (by linarith only [v])⟩

theorem splice_previous (e : F i = Products.level a.band u)
    (test : z.admissible a.band u p = true) :
    previous (splice F a z u i) a (i+z.n) z.right := by
  intro d x dl dh _
  have q := SliceData.unpack test x
  have g := q.pos
  rw [splice_at e g,Nat.cast_add,splice_right _ e (by linarith only [g,dh]),phase_value,
    show ((i:ℝ)+z.n-d-i)/z.n=1-d/z.n by
      have r : 0 < (z.n:ℝ) := by linarith only [g]
      field_simp
      ring]
  exact prior_line q dl dh

theorem splice_price (e : F i = Products.level a.band u)
    (test : z.admissible a.band u p = true) (old : previous F a i p)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : 0 < h') (hh : h' ≤ 1)
    (pos : 0 ≤ y-h') (time : y=(i:ℝ)+z.n*t) (x : ℝ) :
    h' * Curve.avg t (z.low.value a.band x) (z.high.value a.band x) ≤
      (z.along a.band u t).height x - (splice F a z u i (y-h')).height x := by
  have q := SliceData.unpack test x
  have g := q.pos
  rw [phase_value]
  apply slope q ht hl hh
  · intro h0
    rw [splice_right _ e (by linarith only [time,h0]),phase_value]
    have np : 0 < (z.n:ℝ) := by linarith only [g]
    rw [show (y-h'-i)/z.n=t-h'/z.n by rw [time]; field_simp; ring]
  intro h0
  have a0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) z.n) ht.1
  have r := old (h'-z.n*t) x (sub_nonneg.mpr h0)
    (by linarith only [hh,a0]) (by linarith only [pos,time])
  rw [e,show (i:ℝ)-(h'-z.n*t) = y-h' by linarith only [time]] at r
  rw [splice_left _ _ _ _ (by linarith only [time,h0])]
  exact r

end
end Prophet58.Support.Delay
