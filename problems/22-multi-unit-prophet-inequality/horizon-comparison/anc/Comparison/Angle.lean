import Comparison.Bridge
import Comparison.Geometry

/-! Interpolate the units of position along with both trial offsets.
The lower and upper units are deliberately simple enclosures. -/
namespace Prophet58.Support
open Channel Set

structure Angle where
  band : Band
  B : ℕ
  L : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  low : Tariffs
  high : Tariffs

namespace Angle

def minStep (a : Angle) := min a.u₀ a.u₁ + min a.v₀ a.v₁
def maxStep (a : Angle) := max a.u₀ a.u₁ + max a.v₀ a.v₁
def tail (a : Angle) := (a.maxStep+S-1)/S
def finish (a : Angle) := 2*a.band.J+1+a.tail

def valid (a : Angle) : Bool :=
  decide (5 ≤ a.band.low ∧ a.band.low ≤ a.band.high ∧
    18 ≤ a.B ∧ a.B ≤ a.L+1 ∧ 0 < a.band.R ∧ 0 < a.band.J ∧
    0 < a.minStep ∧ a.maxStep ≤ a.tail*S ∧
    a.low.deg=a.high.deg ∧ a.low.deg+1 ≤ a.B) &&
    a.low.valid && a.high.valid

def testUnits (a : Angle) (b c f low H : ℕ) : Bool :=
  decide (2*H*low + S*((2*a.band.J+1+2*a.band.offset)*S+2*f) ≤
    2*H*b*S+2*c*S*S)

noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {a : Angle} {K t x : ℝ} {c f b low H : ℕ}

def center (a : Angle) := (a.band.J:ℝ)+1/2
def left (a : Angle) (c f : ℕ) := (c:ℝ)-a.band.offset-f/(S:ℝ)
def stride (a : Angle) (K t : ℝ) :=
  blend t (a.u₀/(S:ℝ)) (a.u₁/(S:ℝ)) +
  weighted a.band.low K a.band.high t (a.v₀/(S:ℝ)) (a.v₁/(S:ℝ))
def amount (a : Angle) (t : ℝ) :=
  blend t (a.low.amount a.band) (a.high.amount a.band)

structure Good (a : Angle) : Prop where
  cap : 5 ≤ a.band.low
  order : a.band.low ≤ a.band.high
  size : 18 ≤ a.B
  time : a.B ≤ a.L+1
  grid : 0 < a.band.R
  radius : 0 < a.band.J
  floor : 0 < a.minStep
  ceil : a.maxStep ≤ a.tail*S
  matchDeg : a.low.deg = a.high.deg
  degree : a.low.deg+1 ≤ a.B
  forLow : a.low.valid = true
  forHigh : a.high.valid = true

theorem good (ok : a.valid = true) : Good a := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨l,h,s,t,g,r,f,c,m,d⟩,u⟩,v⟩ := ok
  exact ⟨l,h,s,t,g,r,f,c,m,d,u,v⟩

structure Chosen (a : Angle) (K t : ℝ) : Prop where
  data : Good a
  cap : 0 < K
  lo : 0 ≤ t
  hi : t ≤ 1
  eq : K = blend t a.band.low a.band.high

theorem choose (v : a.valid = true) (kl : a.band.low ≤ K) (kh : K ≤ a.band.high) :
    ∃ t, Chosen a K t := by
  obtain ⟨r,l,h,k⟩ := fraction kl kh
  have g := good v
  have p : 0 < (a.band.low:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) g.cap)
  exact ⟨r,g,p.trans_le kl,l,h,k⟩

theorem blend_range {A B : ℕ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    ((min A B:ℕ):ℝ)/S ≤ blend t (A/(S:ℝ)) (B/(S:ℝ)) ∧
    blend t (A/(S:ℝ)) (B/(S:ℝ)) ≤ ((max A B:ℕ):ℝ)/S := by
  have m : ((min A B:ℕ):ℝ)/S ≤ A/(S:ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) S_pos.le
  have n : ((min A B:ℕ):ℝ)/S ≤ B/(S:ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) S_pos.le
  have p : (A:ℝ)/S ≤ (max A B:ℕ)/(S:ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) S_pos.le
  have q : (B:ℝ)/S ≤ (max A B:ℕ)/(S:ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) S_pos.le
  exact ⟨(blend_const t _).symm.le.trans (blend_mono lo hi m n),
    (blend_mono lo hi p q).trans (blend_const t _).le⟩

theorem Chosen.range (e : Chosen a K t) :
    a.minStep/(S:ℝ) ≤ a.stride K t ∧ a.stride K t ≤ a.maxStep/(S:ℝ) := by
  obtain ⟨r,h,m⟩ := weighted_mix e.cap (Nat.cast_nonneg _) (Nat.cast_nonneg _) e.lo e.hi e.eq
  obtain ⟨l,u⟩ := blend_range (A:=a.u₀) (B:=a.u₁) e.lo e.hi
  obtain ⟨f,g⟩ := blend_range (A:=a.v₀) (B:=a.v₁) h.1 h.2
  simp only [stride,m,minStep,maxStep,Nat.cast_add,add_div]
  exact ⟨add_le_add l f,add_le_add u g⟩

theorem Chosen.bounds (e : Chosen a K t) : 0 < a.stride K t ∧ a.stride K t ≤ a.tail := by
  have v : (a.maxStep:ℝ) ≤ a.tail*(S:ℝ) := by exact_mod_cast e.data.ceil
  exact ⟨(div_pos (Nat.cast_pos.mpr e.data.floor) S_pos).trans_le e.range.1,
    e.range.2.trans ((div_le_iff₀ S_pos).mpr v)⟩

theorem units (h : a.testUnits b c f low H = true) :
    a.center + H/(S:ℝ) * (low/(S:ℝ)-b) ≤ a.left c f := by
  have p := S_pos
  have j := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true h)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at j
  unfold center left
  field_simp
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right j p.le]

theorem locate (e : Chosen a K t) (minT : a.testUnits b c f low a.minStep = true)
    (maxT : a.testUnits b c f low a.maxStep = true)
    (l : a.left c f ≤ a.center + a.stride K t * (x-b)) :
    low/(S:ℝ) ≤ x := by
  have z : a.center + a.stride K t * (low/(S:ℝ)-b) ≤ a.left c f := by
    rcases le_total 0 (low/(S:ℝ)-b) with g|g
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right e.range.2 g)).trans (units maxT)
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right e.range.1 g)).trans (units minT)
  have j := le_of_mul_le_mul_left (le_of_add_le_add_left (z.trans l)) e.bounds.1
  linarith only [j]

end
end Angle
end Prophet58.Support

