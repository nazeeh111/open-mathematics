import Comparison.Scale
import Comparison.Jump
import Comparison.Interpolation

/-!
A rectangle uses one grid. Units on the horizontal axis are chosen
separately for each selection budget. After multiplication by that
budget the change of units is affine, so the two endpoint tests suffice.
-/
namespace Prophet58.Support
open Channel Set

structure Region where
  band : Band
  B : ℕ
  L : ℕ
  anchor : ℕ

namespace Region

def ready (r : Region) : Bool :=
  decide (5 ≤ r.band.low ∧ r.band.low ≤ r.band.high ∧
    18 ≤ r.B ∧ r.B ≤ r.L+1 ∧ 1 ≤ r.anchor ∧ 1 ≤ r.band.R ∧ 1 ≤ r.band.J)

def num (r : Region) (K : ℕ) :=
  r.band.R * (S^2*r.B*K + r.anchor^2*(r.B+K))

def den (r : Region) (K : ℕ) := 2*S*r.anchor*r.B*K

/-- Offsets c,f stand for the left boundary c−f/S in padded coordinates. -/
def floorTest (r : Region) (b c f low K : ℕ) : Bool :=
  decide (2*r.num K*low + r.den K*((2*r.band.J+1+2*r.band.offset)*S + 2*f) ≤
      2*r.num K*b*S + 2*r.den K*c*S)

/-- The step length between the two child coordinates is
(c−v)+(t−f)/S. -/
def shiftTest (r : Region) (c f v t g K : ℕ) : Bool :=
  decide (r.num K*g + r.den K*(v*S+f) ≤ r.den K*(c*S+t))

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def center (r : Region) := (r.band.J:ℝ)+1/2
def stride (r : Region) (K : ℝ) := (r.band.R:ℝ) * unitStep (r.anchor/(S:ℝ)) r.B K
def left (r : Region) (c f : ℕ) := (c:ℝ)-r.band.offset-f/(S:ℝ)
def step (c f v t : ℕ) := ((c:ℝ)-v)+(t/(S:ℝ)-f/(S:ℝ))

variable {r : Region} {K c f v t g low b m : ℕ} {p w : ℝ}

theorem specifications (h : r.ready = true) :
    5 ≤ r.band.low ∧ r.band.low ≤ r.band.high ∧
    18 ≤ r.B ∧ r.B ≤ r.L+1 ∧ 1 ≤ r.anchor ∧ 1 ≤ r.band.R ∧ 1 ≤ r.band.J :=
  of_decide_eq_true h

theorem stride_pos (h : r.ready = true) (hk : 0 < K) : 0 < r.stride K := by
  obtain ⟨_,_,y,_,a,s,_⟩ := specifications h
  have u : 0 < r.B := by omega
  exact mul_pos (Nat.cast_pos.mpr s)
    (unitStep_pos (div_pos (Nat.cast_pos.mpr a) S_pos) (Nat.cast_pos.mpr u)
      (Nat.cast_pos.mpr hk))

theorem den_pos (h : r.ready = true) (hk : 0 < K) : 0 < (r.den K:ℝ) := by
  obtain ⟨_,_,y,_,a,_⟩ := specifications h
  have u : 0 < r.B := by omega
  have t : 0 < r.anchor := a
  unfold den S
  positivity

theorem normalization (h : r.ready = true) (hk : 0 < K) :
    (r.den K:ℝ) * r.stride K = r.num K := by
  obtain ⟨_,_,y,_,a,_⟩ := specifications h
  have m : 0 < (r.B:ℝ) := Nat.cast_pos.mpr (by omega)
  have e : 0 < (r.anchor:ℝ) := Nat.cast_pos.mpr a
  have k : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have u := S_pos
  simp only [stride,unitStep,den,num,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add]
  field_simp
  ring

theorem mix_stride (h : r.ready = true) (hk : 0 < K)
    (e : (K:ℝ)=(1-p)*r.band.low+p*r.band.high) :
    K*r.stride K = (1-p)*r.band.low*r.stride r.band.low + p*r.band.high*r.stride r.band.high := by
  obtain ⟨s,t,_⟩ := specifications h
  have a : (0:ℝ) < r.band.low := Nat.cast_pos.mpr (by omega)
  have d : (0:ℝ) < r.band.high := Nat.cast_pos.mpr (by omega)
  unfold stride
  rw [mul_left_comm (K:ℝ),unitStep_mix a d (Nat.cast_pos.mpr hk) e]
  ring

theorem floor_sound (h : r.ready = true) (hk : 0 < K)
    (ok : r.floorTest b c f low K = true) :
    r.center + r.stride K * (low/(S:ℝ)-b) ≤ r.left c f := by
  have sp := S_pos
  have dp := r.den_pos h hk
  have j := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true ok)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,← normalization h hk] at j
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)*r.den K*S by positivity)
  unfold center left
  rw [mul_add,mul_assoc _ (S:ℝ) (r.stride K*_),
    mul_left_comm (S:ℝ) (r.stride K),mul_sub (S:ℝ),mul_div_cancel₀ _ sp.ne',
    mul_sub (2*_*_ : ℝ),mul_assoc _ (S:ℝ) (f/(S:ℝ)),mul_div_cancel₀ _ sp.ne']
  linarith only [j]

theorem shift_sound (h : r.ready = true) (hk : 0 < K)
    (ok : r.shiftTest c f v t g K = true) :
    r.stride K*(g/(S:ℝ)) ≤ step c f v t := by
  have sp := S_pos
  have dp := r.den_pos h hk
  have j := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true ok)
  simp only [Nat.cast_mul,Nat.cast_add,← normalization h hk] at j
  apply le_of_mul_le_mul_left _ (show 0 < (r.den K:ℝ)*S by positivity)
  unfold step
  rw [mul_assoc,mul_left_comm (S:ℝ) (r.stride K),mul_div_cancel₀ _ sp.ne',
    mul_assoc _ (S:ℝ),mul_add (S:ℝ),mul_sub (S:ℝ) (t/(S:ℝ)),mul_div_cancel₀ _ sp.ne',
    mul_div_cancel₀ _ sp.ne']
  linarith only [j]

theorem inside (h : r.ready = true) (hl : r.band.low ≤ K) (hu : K ≤ r.band.high)
    (l : r.floorTest b c f low r.band.low = true)
    (u : r.floorTest b c f low r.band.high = true)
    (pos : r.left c f ≤ r.center + r.stride K * (w-b)) :
    low/(S:ℝ) ≤ w := by
  obtain ⟨a,s,_,_,y,d,_⟩ := specifications h
  have ll : 0 < r.band.low := by omega
  have kk := ll.trans_le hl
  have uu := kk.trans_le hu
  have t := div_pos (show 0 < (r.anchor:ℝ) from Nat.cast_pos.mpr y) S_pos
  have p := Nat.cast_nonneg (α:=ℝ) r.band.R
  have g := mul_le_mul_of_nonneg_left
    (unitStep_antitone (m:=(r.B:ℝ)) t ((Nat.cast_pos (α:=ℝ)).mpr ll) (Nat.cast_le.mpr hl)) p
  have j := mul_le_mul_of_nonneg_left
    (unitStep_antitone (m:=(r.B:ℝ)) t ((Nat.cast_pos (α:=ℝ)).mpr kk) (Nat.cast_le.mpr hu)) p
  change r.stride K ≤ r.stride r.band.low at g
  change r.stride r.band.high ≤ r.stride K at j
  have lower : r.center + r.stride K * (low/(S:ℝ)-b) ≤ r.left c f := by
    rcases le_total 0 (low/(S:ℝ)-b) with z|z
    · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right g z)) (floor_sound h ll l)
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right j z)) (floor_sound h uu u)
  have e := le_of_mul_le_mul_left (le_of_add_le_add_left (lower.trans pos)) (stride_pos h kk)
  linarith only [e]

end
end Region
end Prophet58.Support

