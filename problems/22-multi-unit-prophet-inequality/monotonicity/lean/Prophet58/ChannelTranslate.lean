import Prophet58.ChannelCurve

/-! A translate of a quadratic cardinal spline has at most one
interior knot on a cell. Two middle control ordinates suffice. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1700000

def leftV (v : Profile) (i : ℤ) (r : ℝ) := piece v (i-1) (1-r)
def middleV (v : Profile) (i : ℤ) (r : ℝ) (right : Bool) :=
  if right then leftV v (i+1) r - grad v i (1-r)/2
  else leftV v i r + grad v (i-1) (1-r)/2
def translate (v : Profile) (i : ℤ) (r s : ℝ) (right : Bool) :=
  quad (leftV v i r) (middleV v i r right) (leftV v (i+1) r) s
def third (v : Profile) (i : ℤ) :=
  (v (i+1) - 3*v i + 3*v (i-1) - v (i-2))/2

private theorem terms (v : Profile) (i : ℤ) (r s : ℝ) :
    translate v i r s false =
        piece v (i-1) (1+s-r) + third v i * (s*(1-r))^2 ∧
    translate v i r s true =
        piece v i (s-r) - third v i * ((1-s)*r)^2 ∧
    piece v i (s-r) = piece v (i-1) (1+s-r) + third v i*(s-r)^2 := by
  simp only [translate,quad,leftV,middleV,if_true,Bool.false_eq_true,if_false,
    grad,inc,piece,third,sub_add_cancel,add_sub_cancel,
    show i-1-1=i-2 by omega]
  constructor
  · ring
  constructor <;> ring

variable {s r z : ℝ}

theorem translated (v : Profile) (i : ℤ) (hr : r ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ e, heightAt v (i+s-r) ≤ translate v i r s e := by
  obtain ⟨a,b,c⟩ := terms v i r s
  rcases le_total s r with h|h
  · have ht : 1+s-r ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith only [hr.2,hs.1],by linarith only [h]⟩
    rw [show (i:ℝ)+s-r=((i-1:ℤ):ℝ)+(1+s-r) by push_cast;ring,
      (on_cell v (i-1) ht).1]
    rcases le_total 0 (third v i) with v₀|v₀
    · refine ⟨false,?_⟩
      rw [a]
      exact le_add_of_nonneg_right (mul_nonneg v₀ (sq_nonneg _))
    refine ⟨true,?_⟩
    rw [b,c]
    have l : r-s ≤ (1-s)*r := by
      linarith only [mul_nonneg hs.1 (sub_nonneg.mpr hr.2)]
    have u := mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (sub_nonneg.mpr h) l 2) v₀
    linarith only [u]
  · have ht : s-r ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr h,by linarith only [hs.2,hr.1]⟩
    rw [add_sub_assoc,(on_cell v i ht).1]
    rcases le_total (third v i) 0 with v₀|v₀
    · refine ⟨true,?_⟩
      rw [b]
      linarith only [mul_nonpos_of_nonpos_of_nonneg v₀ (sq_nonneg ((1-s)*r))]
    refine ⟨false,?_⟩
    rw [a,c]
    have l : s-r ≤ s*(1-r) := by
      linarith only [mul_nonneg hr.1 (sub_nonneg.mpr hs.2)]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h) l 2) v₀)

def controlAt (v : Profile) (i : ℤ) (mid : Bool) :=
  if mid then v i else (v (i-1)+v i)/2

def speedAt (v : Profile) (i : ℤ) (mid : Bool) :=
  if mid then (v (i+1)-v (i-1))/2 else v i-v (i-1)

def remainder (v : Profile) (x z : ℝ) :=
  heightAt v (x-z)+z*slopeAt v x-heightAt v x

def offsetAt (v : Profile) (i d : ℤ) (z : ℝ) (mid right : Bool) : ℝ :=
  (if mid then middleV v (i-d) (z-d) right else leftV v (i-d) (z-d)) +
    z*speedAt v i mid - controlAt v i mid

theorem express_piece (v : Profile) (i : ℤ) (s : ℝ) :
    piece v i s =
      quad (controlAt v i false) (controlAt v i true) (controlAt v (i+1) false) s := by
  simp [controlAt,piece]

theorem express_grad (v : Profile) (i : ℤ) (s : ℝ) :
    grad v i s =
      quad (speedAt v i false) (speedAt v i true) (speedAt v (i+1) false) s := by
  simp only [speedAt,grad,quad,inc,if_true,Bool.false_eq_true,if_false,add_sub_cancel]
  ring

theorem remainder_bound (v : Profile) (i d : ℤ)
    (hz : z-d ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ e, remainder v (i+s) z ≤
      quad (offsetAt v i d z false false) (offsetAt v i d z true e)
        (offsetAt v (i+1) d z false false) s := by
  obtain ⟨e,h⟩ := translated v (i-d) hz hs
  have a := on_cell v i hs
  rw [show ((i-d:ℤ):ℝ)+s-(z-d)=(i:ℝ)+s-z by push_cast;ring] at h
  refine ⟨e,?_⟩
  rw [remainder,a.1,a.2,express_piece,express_grad]
  refine le_trans (sub_le_sub (add_le_add h le_rfl) le_rfl) ?_
  apply le_of_eq
  simp only [translate,offsetAt,if_true,Bool.false_eq_true,if_false,
     show i+1-d=i-d+1 by omega,quad]
  ring

end
end Prophet58.Channel
