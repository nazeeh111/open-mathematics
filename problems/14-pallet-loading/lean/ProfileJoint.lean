import ProfileProjection

/-! When the pure width profiles support all fitting width profiles,
one table is equivalent to one rounded height projection. Interchange
the two labels for the second projection. -/

namespace PalletLoading.Support.Sampling.Profile
open AxisChange Progression

variable {W H u v a b P R k l c : ℕ}

/-- P slots of length u, R of length v. Either length may be larger. -/
structure Span (W u v P R : ℕ) : Prop where
  hu : 0<u
  hv : 0<v
  hp : 0<P
  hr : 0<R
  left : W/u=P
  right : W/v=R
  support : FitsInto W u v (P*R) R P

def rounded (P R k : ℕ) := need R (k*P) 0

theorem rounded_le (hr : 0<R) : rounded P R k≤c ↔ k*P≤R*c := by
  rw [rounded,need_le hr,add_zero]

theorem Span.swap (x : Span W u v P R) : Span W v u R P := by
  refine ⟨x.hv,x.hu,x.hr,x.hp,x.right,x.left,?_⟩
  intro i j fit
  rw [add_comm,mul_comm R P]
  exact x.support j i (by rwa [add_comm])

private theorem Span.limit (x : Span W u v P R) (t : RealTable W H u v k l) :
    Upper H u v l P (rounded P R k) := by
  obtain ⟨c,_,f⟩ := t.first
  have rp : (0:ℝ)<R := by exact_mod_cast x.hr
  have s : Supports W u v ((P:ℝ)/R) (((W/u:ℕ):ℝ)+0) := by
    intro i j fit
    have e : (i:ℝ)*R+j*(P:ℝ)≤(P:ℝ)*R := by exact_mod_cast x.support i j fit
    apply le_of_mul_le_mul_right _ rp
    rw [add_zero,add_mul,mul_assoc,div_mul_cancel₀ _ rp.ne',x.left]
    exact e
  have z := f.along _ 0 (div_nonneg (Nat.cast_nonneg P) rp.le) le_rfl zero_le_one s
  have h := mul_le_mul_of_nonneg_right z rp.le
  rw [mul_assoc,div_mul_cancel₀ _ rp.ne',sub_zero,one_mul,zero_mul,add_zero,mul_comm (c:ℝ)] at h
  have low := (rounded_le x.hr).mpr (show k*P≤R*c by exact_mod_cast h)
  have upper := f.left
  rw [x.left] at upper
  intro w q y hw hy h1 g
  have bound : (rounded P R k:ℝ)≤c := by exact_mod_cast low
  exact le_trans (add_le_add bound le_rfl) (upper w q y hw hy h1 g)

private theorem Span.active (x : Span W u v P R) :
    Crossing W u v 0 R (((P:ℝ)+1)/R) := by
  have rp : (0:ℝ)<R := by exact_mod_cast x.hr
  refine ⟨div_pos (by positivity) rp,x.hr,?_,?_,?_,by simp⟩
  · rw [zero_mul,zero_add,← x.right]
    exact Nat.div_mul_le_self W v
  · intro i j fit
    have small : j≤R := by
      rw [← x.right]
      exact (Nat.le_div_iff_mul_le x.hv).mpr (by omega)
    have e : (i:ℝ)*R+j*(P:ℝ)≤(P:ℝ)*R := by exact_mod_cast x.support i j fit
    have h : (j:ℝ)≤R := by exact_mod_cast small
    apply le_of_mul_le_mul_right _ rp
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ rp.ne',x.left]
    linarith
  · rw [Nat.cast_zero,zero_add,mul_comm,div_mul_cancel₀ _ rp.ne',x.left]

private theorem Span.build (x : Span W u v P R) (upper : Upper H u v l P c)
    (low : k*P≤R*c) : RealTable W H u v k l := by
  have slope : k≤H/u*R := by
    apply Nat.le_of_mul_le_mul_right _ x.hp
    linarith only [low,Nat.mul_le_mul_left R (upper.zero x.hu)]
  have f : First W H u v k l c (c+H/u) := by
    refine ⟨by rw [x.left]; exact upper,by rw [x.left]; exact upper.step,?_⟩
    intro z t _ ht _ wall
    have fit : 0*u+R*v≤W := by
      rw [zero_mul,zero_add,← x.right]
      exact Nat.div_mul_le_self W v
    have s := wall 0 R fit
    rw [Nat.cast_zero,zero_add,x.left] at s
    have e : (k:ℝ)*P≤(R:ℝ)*c := by exact_mod_cast low
    have b : (k:ℝ)≤((H/u:ℕ):ℝ)*R := by exact_mod_cast slope
    have rp : (0:ℝ)<R := by exact_mod_cast x.hr
    apply le_of_mul_le_mul_left _ rp
    rw [Nat.cast_add]
    linarith only [e,mul_le_mul_of_nonneg_right b ht,
      mul_le_mul_of_nonneg_left s (Nat.cast_nonneg k)]
  exact f.table x.hu x.active slope

theorem Span.table (x : Span W u v P R) :
    RealTable W H u v k l ↔ Three.Hull H v u H P (rounded P R k) l := by
  rw [← upper_iff_hull x.hu x.hv x.hp]
  exact ⟨x.limit,fun h => x.build h ((rounded_le x.hr).mp le_rfl)⟩

theorem Span.two (x : Span W b a P R) :
    (RealTable W H a b k l ∧ RealTable W H b a l k) ↔
    (Three.Hull H a b H P (rounded P R l) k ∧
      Three.Hull H b a H R (rounded R P k) l) := by
  rw [x.table,x.swap.table,and_comm]

theorem Span.necessary (x : Span W b a P R) (p : RealSplit W H a b k l) :
    Three.Hull H a b H P (rounded P R l) k ∧
      Three.Hull H b a H R (rounded R P k) l :=
  x.two.mp (p.tables x.hv x.hu)

#print axioms rounded_le
#print axioms Span.table
#print axioms Span.two
#print axioms Span.necessary
end PalletLoading.Support.Sampling.Profile
