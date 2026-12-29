import SupportAxes
import Mathlib.Tactic.Linarith

/-! Exact evaluation of a two-length support function. Instead of visiting
each fitting sum, take Euclidean remainders of an affine floor. If the
remaining linear coefficient is negative, exchange the roles of columns
and positive levels. There is at most one recursive call per division. -/

namespace PalletLoading.Support
open AxisChange

namespace Peak

/-- An upper bound on the integer points below an affine line. The
coefficient β of the unbounded lower coordinate is nonnegative. -/
def Below (U n p t α β M : ℤ) : Prop :=
  ∀ x y : ℤ, 0 ≤ x → x ≤ U → y*n ≤ p*x+t → α*x+β*y ≤ M

variable {U n p t α β M r s Y : ℤ}

/-- Subtract the integral affine part of the floor. -/
private theorem reduce :
    Below U n p t α β M ↔
    Below U n (p%n) (t%n) (α+β*(p/n)) β (M-β*(t/n)) := by
  have hpx (x : ℤ) : n*(p/n)*x+(p%n)*x=p*x := by
    rw [← add_mul,Int.ediv_add_emod]
  have ht := Int.ediv_add_emod t n
  constructor
  · intro h x y hx hu fit
    have hit := h x (y+(p/n)*x+t/n) hx hu (by linarith only [fit,hpx x,ht])
    linarith only [hit]
  · intro h x y hx hu fit
    have hit := h x (y-(p/n)*x-t/n) hx hu (by linarith only [fit,hpx x,ht])
    linarith only [hit]

private theorem top (hn : 0<n) (hr : 0≤r) (hY : Y=(r*U+s)/n)
    {x y : ℤ} (hu : x≤U) (fit : y*n ≤ r*x+s) : y≤Y := by
  rw [hY,Int.le_ediv_iff_mul_le hn]
  exact fit.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu hr) _)

private theorem endpoint (hn : 0<n) (hu : 0≤U) (hr : 0≤r)
    (ha : 0≤α) (hb : 0≤β) (hY : Y=(r*U+s)/n) :
    Below U n r s α β M ↔ α*U+β*Y ≤ M := by
  constructor
  · exact fun h => h U Y hu le_rfl ((Int.le_ediv_iff_mul_le hn).mp hY.le)
  · intro h x y _ hx fit
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left (top hn hr hY hx fit) hb)).trans h

/-- For positive levels y put u=Y-y and v=-x. The new slope has
denominator r. Nonpositive levels contribute at most the origin.
The transformed inequality allows x>U, where replacing x by U only
improves the objective. -/
private theorem dual (hn : 0<n) (hu : 0≤U) (hr : 0≤r) (hs : 0≤s) (hs' : s<n)
    (ha : α≤0) (hb : 0≤β) (hY : Y=(r*U+s)/n) :
    Below U n r s α β M ↔ 0≤M ∧ Below (Y-1) r n (s-Y*n) (-β) (-α) (M-β*Y) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 0 le_rfl hu (by simpa using hs),?_⟩
    intro u v hu0 hu1 fit
    have left : (Y-u)*n ≤ r*(-v)+s := by linarith only [fit]
    have small := mul_le_mul_of_nonneg_right (show 1≤Y-u by omega) hn.le
    have hv : 0 ≤ -v := by
      by_contra bad
      have neg := mul_nonpos_of_nonneg_of_nonpos hr (lt_of_not_ge bad).le
      linarith only [small,left,neg,hs']
    by_cases within : -v≤U
    · have c := h (-v) (Y-u) hv within left
      linarith only [c]
    · have right := (Int.le_ediv_iff_mul_le hn).mp hY.le
      have f := mul_le_mul_of_nonneg_right (show Y-u≤Y by omega) hn.le
      have c := h U (Y-u) hu le_rfl (f.trans right)
      have d := mul_le_mul_of_nonpos_left (lt_of_not_ge within).le ha
      linarith only [c,d]
  · rintro ⟨zero,h⟩ x y hx hx' fit
    by_cases hy : y≤0
    · exact (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy)).trans zero
    · have c := h (Y-y) (-x) (sub_nonneg.mpr (top hn hr hY hx' fit)) (by omega)
        (by linarith only [fit])
      linarith only [c]

/-- The depth parameter is a decreasing counter. The calculation
returns at a zero remainder or earlier when the endpoint is best. -/
def evaluate : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, _, _, _ => 0
  | fuel+1, U, n, p, t, α, β =>
    let r := p%n
    let s := t%n
    let D := α+β*(p/n)
    let Y := (r*U+s)/n
    β*(t/n) + if 0≤D then D*U+β*Y
      else if 0<Y then max 0 (β*Y + evaluate fuel (Y-1) r n (s-Y*n) (-β) (-D))
      else 0

theorem evaluate_iff (fuel : ℕ) (hn : 0<n) (hu : 0≤U) (hb : 0≤β)
    (enough : n≤fuel) : evaluate fuel U n p t α β ≤ M ↔ Below U n p t α β M := by
  induction fuel generalizing U n p t α β M with
  | zero => omega
  | succ fuel ih =>
    let r := p%n
    let s := t%n
    let D := α+β*(p/n)
    let Y := (r*U+s)/n
    have hr : 0≤r := Int.emod_nonneg p hn.ne'
    have hr' : r<n := Int.emod_lt_of_pos p hn
    have hs : 0≤s := Int.emod_nonneg t hn.ne'
    have hs' : s<n := Int.emod_lt_of_pos t hn
    have hY : Y=(r*U+s)/n := rfl
    rw [evaluate,reduce]
    change β*(t/n) + (if 0≤D then D*U+β*Y
      else if 0<Y then max 0 (β*Y + evaluate fuel (Y-1) r n (s-Y*n) (-β) (-D))
      else 0) ≤ M ↔ Below U n r s D β (M-β*(t/n))
    by_cases hd : 0≤D
    · rw [if_pos hd,endpoint hn hu hr hd hb hY]
      omega
    · have neg : D≤0 := by omega
      rw [if_neg hd,dual hn hu hr hs hs' neg hb hY]
      by_cases hy : 0<Y
      · have rp : 0<r := by
          by_contra e
          have z : r=0 := by omega
          have f := (Int.le_ediv_iff_mul_le hn).mp hY.le
          rw [z,zero_mul,zero_add] at f
          have g := mul_le_mul_of_nonneg_right (show 1≤Y by omega) hn.le
          omega
        rw [if_pos hy,← ih rp (show 0≤Y-1 by omega) (neg_nonneg.mpr neg) (by omega)]
        omega
      · have empty : Below (Y-1) r n (s-Y*n) (-β) (-D) (M-β*(t/n)-β*Y) := by
          intro x y hx hx' _
          omega
        rw [if_neg hy,and_iff_left empty]
        omega

end Peak

/-- Maximum transformed length i*c+j*d among all i*a+j*b≤W.
The first variable in the affine floor calculation is j. -/
def wall (W a b c d : ℕ) : ℕ :=
  (Peak.evaluate a (W/b : ℕ) a (-(b:ℤ)) W d c).toNat

variable {W a b c d A : ℕ}

theorem wall_le_iff (ha : 0<a) (hb : 0<b) :
    wall W a b c d ≤ A ↔ FitsInto W a b A c d := by
  unfold wall
  rw [Int.toNat_le,Peak.evaluate_iff a (by omega)
    (Int.ofNat_nonneg (W/b)) (Int.ofNat_nonneg c) le_rfl]
  constructor
  · intro h i j fit
    have h₁ : j≤W/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    have h₂ : (i:ℤ)*a+j*b≤W := by exact_mod_cast fit
    have bound := h j i (by omega) (by omega) (by linarith only [h₂])
    have h₃ : (i:ℤ)*c+j*d≤A := by linarith only [bound]
    exact_mod_cast h₃
  · intro h x y hx hx' fit
    have jx : (x.toNat:ℤ)=x := by omega
    have bx : x.toNat*b≤W := (Nat.le_div_iff_mul_le hb).mp (by omega)
    have room : y.toNat*a+x.toNat*b≤W := by
      by_cases hy : 0≤y
      · have iy : (y.toNat:ℤ)=y := by omega
        have f : (y.toNat:ℤ)*a+(x.toNat:ℤ)*b≤W := by
          rw [iy,jx]
          linarith only [fit]
        exact_mod_cast f
      · rw [show y.toNat=0 by omega,zero_mul,zero_add]
        exact bx
    have cost : (y.toNat:ℤ)*c+(x.toNat:ℤ)*d≤A := by exact_mod_cast h _ _ room
    rw [jx] at cost
    have extra := mul_le_mul_of_nonneg_right (show y≤(y.toNat:ℤ) by omega)
      (show (0:ℤ)≤c by omega)
    linarith only [cost,extra]

theorem wall_eq (ha : 0<a) (hb : 0<b) :
    wall W a b c d = liftAt a b c d W :=
  le_antisymm ((wall_le_iff ha hb).mpr ((wall_iff ha hb).mpr le_rfl))
    ((wall_iff ha hb).mp ((wall_le_iff ha hb).mp le_rfl))

#print axioms Peak.evaluate_iff
#print axioms wall_le_iff
#print axioms wall_eq
end PalletLoading.Support
