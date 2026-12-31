import Comparison.Angle
import Comparison.RailMix

/-! The charge is tested on a whole row at once. The two inner controls
are sums of three payments. No individual summand has to pay for itself. -/
namespace Prophet58.Support.Delay

open Set Channel Products
structure Panel where
  fromPos : Shift
  toPos : Shift
  cells : ℕ

def priceAt (n c B k v : ℕ) (r : Rate) (s : Shift) : Products :=
  ⟨Ordinates.multiply (B*boost) (Ordinates.term n r.down r.up c ⟨c,0⟩),
   Ordinates.multiply k (Ordinates.term n v v c s)⟩

def Panel.test (q : Panel) (a : Angle) (k u : ℕ) (z : SliceData) : Bool :=
  let b := a.band
  let c := b.offset
  let f := priceAt q.cells c a.B k
  let verify (m : ℕ) := Products.check q.cells m b a.low
  let s := q.fromPos
  let t := q.toPos
  decide (0 < q.cells ∧ q.cells+2 ≤ b.len) &&
  s.ok b (q.cells+1) && t.ok b (q.cells+1) &&
  verify 1 (f u z.low s) &&
  verify 3 (plus (f u z.low t) (plus (f z.mid z.low s) (f z.mid z.high s))) &&
  verify 3 (plus (plus (f z.mid z.low t) (f z.mid z.high t)) (f z.last z.high s)) &&
  verify 1 (f z.last z.high t)

def SliceData.shapes (z : SliceData) (b : Band) (u : ℕ) : Bool :=
  b.shape u && b.shape z.mid && b.shape z.last && z.low.good b && z.high.good b

noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5200
open Curve.Level

def remCost (k : ℝ) (v : Curve.Level) (x d l : ℝ) :=
  l*k*(v.height (x-d)-(v.height x-d*v.slope x))

def amountDue (b : Band) (B k v : ℕ) (r : Rate) (s : Shift) (i : ℕ) (t l : ℝ) :=
  let x := Ordinates.position b b.offset i t
  remCost k (Products.level b v) x (s.val b.offset) l - B*r.value b x

variable {n k B u v i : ℕ} {b : Band} {s : Shift} {r : Rate}
    {a : Angle} {z : SliceData} {q : Panel} {t l : ℝ}

theorem price_ok (len : n+2 ≤ b.len) (sh : s.ok b (n+1) = true)
    (h : b.shape v = true) (f : r.good b = true) :
    Models n (priceAt n b.offset B k v r s) (amountDue b B k v r s) := by
  have c := b.offset_min
  have y : b.offset+(n+1)+1 ≤ b.len+b.offset := by omega
  have w : (Shift.mk b.offset 0).ok b (n+1) = true := by
    simp only [Shift.ok,decide_eq_true_eq]
    exact ⟨c,y,Nat.zero_le _⟩
  simp only [Rate.good,Bool.and_eq_true] at f
  have d := Ordinates.term_ok f.1.2 f.1.1 c y w
  have e := Ordinates.term_ok h h c y sh
  refine ⟨_,_,d.scale (B*boost),e.scale k,fun i t l => ?_⟩
  simp only [amountDue,remCost,Products.level,Ordinates.above,Rate.value,H,
    Shift.val,Nat.cast_zero,Nat.cast_mul,sub_self,zero_div,add_zero,zero_mul,sub_zero]
  ring

def FrameAt (k μ q L : ℝ) (v : Curve.Level) : Curve.Frame :=
  ⟨fun _ => 0,fun x => k*v.height x,L,0,k*v.height q,k*v.slope q,μ⟩

theorem residual (k μ q L d l : ℝ) (v : Curve.Level) :
    Curve.excess (FrameAt k μ q L v) q 0 d l = remCost k v q d l-L := by
  simp only [FrameAt,Curve.excess,remCost]
  ring

theorem middle (k μ x d l A C : ℝ) (v : Curve.Level) :
    2 * Curve.excess (FrameAt k μ x ((A+C)/2) v) x 0 d l =
      (remCost k v x d l-A)+(remCost k v x d l-C) := by
  rw [residual]
  ring

attribute [local irreducible] Products.check

theorem Panel.four (ok : q.test a k u z = true) (sh : z.shapes a.band u = true)
    (p : a.low.valid = true) (w : 0 < a.band.R)
    (hi : i < q.cells) (ht : t ∈ Icc (0:ℝ) 1) :
    let b := a.band
    let x := Ordinates.position b b.offset i t
    let μ := a.low.amount b
    let L := (a.B:ℝ)*z.low.value b x
    let R := (a.B:ℝ)*z.high.value b x
    Curve.Four (FrameAt k μ x L (Products.level b u))
      (FrameAt k μ x ((L+R)/2) (Products.level b z.mid))
      (FrameAt k μ x R (Products.level b z.last)) x 0 (q.fromPos.val b.offset)
        0 (q.toPos.val b.offset) a.low.deg := by
  intro b x μ L R l hl
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,len⟩,s⟩,y⟩,p₀⟩,p₁⟩,p₂⟩,p₃⟩ := ok
  simp only [SliceData.shapes,Bool.and_eq_true] at sh
  obtain ⟨⟨⟨⟨g,h⟩,j⟩,l₀⟩,l₁⟩ := sh
  have f : ∀ {v : ℕ} {r : Rate} {s : Shift}, s.ok a.band (q.cells+1) = true →
      a.band.shape v = true → r.good a.band = true →
      Models q.cells (priceAt q.cells a.band.offset a.B k v r s)
        (amountDue a.band a.B k v r s) :=
    fun k₀ k₁ k₂ => price_ok len k₀ k₁ k₂
  have r₀ := (f s g l₀).bound p w (by decide : 0 < 1) p₀ hi ht hl
  have r₁ := ((f y g l₀).add ((f s h l₀).add (f s h l₁))).bound p w
    (by decide : 0 < 3) p₁ hi ht hl
  have r₂ := (((f y h l₀).add (f y h l₁)).add (f s j l₁)).bound p w
    (by decide : 0 < 3) p₂ hi ht hl
  have r₃ := (f y j l₁).bound p w (by decide : 0 < 1) p₃ hi ht hl
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,amountDue] at r₀ r₁ r₂ r₃
  rw [middle,middle,residual,residual,residual,residual]
  have eq : μ+2*μ=3*μ := by ring
  have eq' : 2*μ+μ=3*μ := by ring
  simp only [FrameAt,eq,eq']
  exact ⟨r₀,r₁,r₂,r₃⟩

end
end Prophet58.Support.Delay
