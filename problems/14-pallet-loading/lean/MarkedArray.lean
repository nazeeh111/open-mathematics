import OneChange
import FullGrid

/-! Balanced blocks with a distinguished vertical position in each row.
The arithmetic uses integers at edges and natural numbers in the
certificate. The area in a row telescopes across the distinguished step. -/
namespace PalletLoading.OneChange
open Balanced Cyclic Lines Grids Finset Samples

variable {a b c d w r n p t g i j k l : ℕ}

private theorem balanced_le (hr : 0<r) (le : i≤k) (j l n : ℕ) :
    F r n (i+j)-F r n j ≤ F r n (k+l)-F r n l + 1 := by
  have h (x : ℕ) : r*(x*n/r) ≤ x*n ∧ x*n < r*(x*n/r)+r := by
    have := Nat.div_add_mod (x*n) r
    have := Nat.mod_lt (x*n) hr
    omega
  have u := h (i+j)
  have v := h j
  have x := h (k+l)
  have y := h l
  rw [Nat.add_mul] at u x
  have ik := Nat.mul_le_mul_right n le
  unfold F
  by_contra! bad
  have mul := Nat.mul_le_mul_left r (show (k+l)*n/r + j*n/r + 2 ≤
      (i+j)*n/r + l*n/r by omega)
  simp only [Nat.add_mul,Nat.mul_add] at mul
  omega

private def loss (r n p d i j : ℕ) :=
  if F r n (i+j) - F r n j + p < (i:ℤ) then d-1 else 0

private def hor (r n p a c d i j : ℕ) :=
  edge (F r n) (d*a) c i j - ((loss r n p d i j*a : ℕ) : ℤ)

private theorem strict_x (hr : 0<r) (hc : c<a) (hd : 0<d)
    (hi : i<k) (j l n p : ℕ) : hor r n p a c d i j < hor r n p a c d k l := by
  have f := mul_le_mul_of_nonneg_left (balanced_le hr hi.le j l n)
    (show (0:ℤ)≤c by omega)
  rw [mul_add,mul_one] at f
  have g := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ k by omega)
    (show (0:ℤ)≤(↑(d*a : ℕ) : ℤ) by omega)
  rw [add_mul,one_mul] at g
  have t : loss r n p d k l*a+a ≤ d*a := by
    rw [← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    unfold loss
    split <;> omega
  unfold hor edge
  omega

private theorem preserve (hr : 0<r) (hc : c<a) (pos : 0<c) (hd : 0<d)
    (eq : edge (F r n) (d*a) c i j ≤ edge (F r n) (d*a) c k l) (p : ℕ) :
    hor r n p a c d i j ≤ hor r n p a c d k l := by
  rcases lt_trichotomy i k with h|h|h
  · exact (strict_x hr hc hd h j l n p).le
  · subst k
    have hstep : F r n (i+j)-F r n j ≤ F r n (i+l)-F r n l := by
      apply le_of_mul_le_mul_left _ (show (0:ℤ)<c by omega)
      unfold edge at eq
      omega
    have pay : loss r n p d i l ≤ loss r n p d i j := by
      unfold loss
      split <;> split <;> omega
    have m := Nat.mul_le_mul_right a pay
    unfold hor
    omega
  · have f := mul_le_mul_of_nonneg_left (balanced_le hr h.le l j n)
      (show (0:ℤ)≤c by omega)
    rw [mul_add,mul_one] at f
    have u := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ i by omega)
      (show (0:ℤ)≤(↑(d*a : ℕ) : ℤ) by omega)
    rw [add_mul,one_mul] at u
    have lim : a≤d*a := Nat.le_mul_of_pos_left _ hd
    unfold edge at eq
    omega

private def rowBox (r n p a c d i j : ℕ) : Box :=
  let X := hor r n p a c d
  let Y := edge (G r n) (d*a) c
  ⟨(X i j).toNat, (Y j i).toNat,
    (X (i+1) j-X i j).toNat, (Y (j+1) i-Y j i).toNat⟩

private theorem one_block (hr : 0<r) (hn : n≤r) (hd : 0<d)
    (side : b=d*a+c) (i j p : ℕ) :
    let z := rowBox r n p a c d i j
    Aligned a b z ∧
    z.w*z.h+loss r n p d (i+1) j*(a*b) =
      d*(a*b)+loss r n p d i j*(a*b) := by
  have hj := jumps hr hn (d*a) c i j
  have step := upper_step hr hn (i+j)
  rw [show i+j+1=i+1+j by omega] at step
  have hl : loss r n p d i j = loss r n p d (i+1) j ∨
      (loss r n p d i j=0 ∧ loss r n p d (i+1) j=d-1 ∧
       F r n (i+1+j)=F r n (i+j)) := by
    have h := monotone_F r n (show i+j≤i+1+j by omega)
    unfold loss
    split <;> split <;> omega
  dsimp only [rowBox,hor]
  rcases hl with l|⟨l,u,e⟩
  · rw [l, sub_sub_sub_cancel_right]
    rcases hj with ⟨g,h⟩ | ⟨g,h⟩
    · rw [g,h,Int.toNat_natCast,Int.toNat_natCast,← side]
      exact ⟨Or.inl ⟨dvd_mul_left _ _,dvd_refl _⟩,by ring⟩
    · rw [g,h,Int.toNat_natCast,Int.toNat_natCast,← side]
      exact ⟨Or.inr ⟨dvd_refl _,dvd_mul_left _ _⟩,by ring⟩
  · have x : edge (F r n) (d*a) c (i+1) j -
        edge (F r n) (d*a) c i j = (↑(d*a) : ℤ) := by
      unfold edge
      rw [e]
      push_cast
      ring
    have y : edge (G r n) (d*a) c (j+1) i -
        edge (G r n) (d*a) c j i = (b:ℤ) := by
      rw [side]
      rcases hj with ⟨g,h⟩ | ⟨g,h⟩ <;> omega
    have m := congrArg (· * a) (Nat.sub_add_cancel hd : d-1+1=d)
    dsimp only at m
    rw [Nat.add_mul, one_mul] at m
    have xs : edge (F r n) (d*a) c (i+1) j - ↑((d-1)*a) -
        (edge (F r n) (d*a) c i j - ↑(0*a : ℕ)) = (a:ℤ) := by omega
    rw [l,u,xs,y,Int.toNat_natCast,Int.toNat_natCast]
    refine ⟨Or.inl ⟨dvd_refl _,dvd_refl _⟩,?_⟩
    rw [zero_mul,add_zero,Nat.add_comm,← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel hd]

private theorem extents (hr : 0<r) (hn : n≤r) (hd : 0<d) (hc : c<a)
    (i j p : ℕ) :
    let z := rowBox r n p a c d i j
    z.x+z.w=(hor r n p a c d (i+1) j).toNat ∧
    z.y+z.h=(edge (G r n) (d*a) c (j+1) i).toNat := by
  have zero : hor r n p a c d 0 j=0 := by simp [hor,loss,edge]
  have hx : 0 ≤ hor r n p a c d i j := by
    rcases Nat.eq_zero_or_pos i with h|h
    · rw [h,zero]
    · exact zero.symm.le.trans (strict_x hr hc hd h j j n p).le
  have hw := strict_x hr hc hd (Nat.lt_succ_self i) j j n p
  have hy := edge_mono (monotone_G hr hn) (d*a) c i (Nat.zero_le j)
  have hv := edge_mono (monotone_G hr hn) (d*a) c i (Nat.le_succ j)
  have yz : edge (G r n) (d*a) c 0 i=0 := by simp [edge]
  have ext (u v : ℤ) (h0 : 0≤u) (le : u≤v) : u.toNat+(v-u).toNat=v.toNat := by omega
  exact ⟨ext _ _ hx hw.le,ext _ _ (yz.symm.le.trans hy) hv⟩

private theorem blocks_apart (hr : 0<r) (hn : n≤r) (hd : 0<d)
    (hc : c<a) (pos : 0<c) (p : ℕ) (ne : i ≠ k ∨ j ≠ l) :
    Apart (rowBox r n p a c d i j) (rowBox r n p a c d k l) := by
  obtain ⟨ei,ej⟩ := extents hr hn hd hc i j p
  obtain ⟨ek,el⟩ := extents hr hn hd hc k l p
  unfold Apart
  rw [ei,ej,ek,el]
  rcases prefix_separated (monotone_F r n) (monotone_G hr hn)
      (fun _ => rfl) (d*a) c (d*a) c ne with h|h|h|h
  · exact Or.inl (Int.toNat_le_toNat (preserve hr hc pos hd h p))
  · exact Or.inr (Or.inl (Int.toNat_le_toNat (preserve hr hc pos hd h p)))
  · exact Or.inr (Or.inr (Or.inl (Int.toNat_le_toNat h)))
  · exact Or.inr (Or.inr (Or.inr (Int.toNat_le_toNat h)))


variable {s x h : ℕ}

private theorem line_limit (hr : 0<r) (cw : w*n≤s*r) (j : ℕ) :
    F r n (w+j)-F r n j ≤ s := by
  have div := Nat.div_add_mod (j*n) r
  have rem := Nat.mod_lt (j*n) hr
  have est : (w+j)*n/r < j*n/r+s+1 := by
    rw [Nat.div_lt_iff_lt_mul hr,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,
      Nat.mul_comm (j*n/r) r]
    omega
  unfold F
  omega

private theorem loss_end (hr : 0<r) (cw : (p+s+1)*n≤s*r) (j d : ℕ) :
    loss r n p d (p+s+1) j = d-1 := by
  have := line_limit hr cw j
  unfold loss
  split <;> omega

private theorem within (hr : 0<r) (hn : n≤r) (hd : 0<d)
    (hc : c<a) (side : b=d*a+c) (slack : a≤p*c+x)
    (cw : (p+s+1)*n≤s*r) (ch : h*r≤h*n+t*r)
    (hi : i<p+s+1) (hj : j<h) :
    Within ((p+s)*b+x) (h*(d*a)+t*c) (rowBox r n p a c d i j) := by
  obtain ⟨ei,ej⟩ := extents hr hn hd hc i j p
  unfold Within
  rw [ei,ej,Int.toNat_le,Int.toNat_le]
  constructor
  · have bound : hor r n p a c d (i+1) j ≤ hor r n p a c d (p+s+1) j := by
      rcases (show i+1 ≤ p+s+1 from hi).eq_or_lt with e|e
      · rw [e]
      · exact (strict_x hr hc hd e j j n p).le
    apply bound.trans
    unfold hor edge
    rw [loss_end hr cw]
    have mul := mul_le_mul_of_nonneg_left (line_limit hr cw j)
      (show (0:ℤ) ≤ c by omega)
    have total : (p+s+1)*(d*a)+c*s ≤ (p+s)*b+x+(d-1)*a := by
      have da := congrArg (· * a) (Nat.sub_add_cancel hd : d-1+1=d)
      dsimp only at da
      rw [Nat.add_mul,one_mul] at da
      rw [side]
      ring_nf at slack da ⊢
      omega
    exact sub_le_iff_le_add.mpr ((add_le_add_left mul _).trans (by exact_mod_cast total))
  · apply (edge_mono (monotone_G hr hn) (d*a) c i hj).trans
    unfold edge
    have mul := mul_le_mul_of_nonneg_left (line_G hr ch i)
      (show (0:ℤ) ≤ c by omega)
    rw [Nat.mul_comm t c]
    exact (add_le_add_left mul _).trans (by exact_mod_cast (le_refl (h*(d*a)+c*t)))

private theorem line_area (hr : 0<r) (hn : n≤r) (hd : 0<d)
    (side : b=d*a+c) (cw : (p+s+1)*n≤s*r) (j : ℕ) :
    ∑ i : Fin (p+s+1), Weight (rowBox r n p a c d i j) =
      ((p+s)*d+1)*(a*b) := by
  let f (i : ℕ) := Weight (rowBox r n p a c d i j)
  have e (k : ℕ) :
      ∑ i ∈ range k, f i + loss r n p d k j*(a*b) = k*d*(a*b) := by
    induction k with
    | zero => simp [loss]
    | succ k ih =>
      rw [sum_range_succ,Nat.add_assoc]
      have h : f k + loss r n p d (k+1) j*(a*b) =
          d*(a*b)+loss r n p d k j*(a*b) := (one_block hr hn hd side k j p).2
      rw [h,Nat.add_comm (d*(a*b)),← Nat.add_assoc,ih,Nat.succ_mul,Nat.add_mul]
  have final := e (p+s+1)
  rw [loss_end hr cw, Nat.succ_mul,Nat.add_mul] at final
  have de := congrArg (· * (a*b)) (Nat.sub_add_cancel hd : d-1+1=d)
  dsimp only at de
  rw [Nat.add_mul,one_mul] at de
  rw [Fin.sum_univ_eq_sum_range f,Nat.add_mul,one_mul]
  omega

/-- A whole marked array. The count refers to tiles after subdivision. -/
theorem array (hr : 0<r) (hn : n≤r) (hd : 0<d)
    (hc : c<a) (cp : 0<c) (side : b=d*a+c) (slack : a≤p*c+x)
    (cw : (p+s+1)*n≤s*r) (ch : h*r≤h*n+t*r) :
    Cert ((p+s)*b+x) (h*(d*a)+t*c) a b (h*(p+s+1))
      (h*((p+s)*d+1)*(a*b)) := by
  let f (u : Fin h × Fin (p+s+1)) := rowBox r n p a c d u.2 u.1
  refine ⟨Fin h × Fin (p+s+1),inferInstance,f,by simp,?_,?_,?_,?_⟩
  · exact fun u => (one_block hr hn hd side u.2 u.1 p).1
  · exact fun u => within hr hn hd hc side slack cw ch u.2.isLt u.1.isLt
  · intro u v hne
    apply blocks_apart hr hn hd hc cp p
    by_contra! e
    exact hne (Prod.ext (Fin.ext e.2) (Fin.ext e.1))
  · rw [Fintype.sum_prod_type]
    have eq (j : Fin h) : ∑ i : Fin (p+s+1), (f (j,i)).w*(f (j,i)).h =
        ((p+s)*d+1)*(a*b) := line_area hr hn hd side cw j
    simp_rw [eq]
    simp [mul_assoc]

/-- The balanced array followed by the remaining ordinary horizontal rows.
No restriction on the size of the grid or on d. -/
theorem base_lower {q y : ℕ} (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (hd : 0<d) (hc : c<a) (pos : 0<c) (side : b=d*a+c)
    (le : g≤q) (gain : (p+1)*g≤s*t) :
    RealPacks ((p+s)*b+x) ((q+t)*b+y) a b
      (d*(p+s)*(q+t)+(p+s)+t+g) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  subst q
  have ch : (t+g)*(p+s+1)≤(t+g)*s+t*(p+s+1) := by
    ring_nf at gain ⊢
    omega
  have base := array (r:=p+s+1) (h:=t+g) (n:=s) (p:=p) (s:=s) (t:=t)
    (by omega) (by omega) hd hc pos side wa.atStep (by rw [mul_comm]) ch
  let top : Box := ⟨0,0,(p+s)*b,(d*k+1)*a⟩
  have fill := one top (a:=a) (b:=b) (Or.inr ⟨dvd_mul_left _ _,dvd_mul_left _ _⟩)
    (show Within ((p+s)*b+x) ((d*k+1)*a) top by simp [top,Within])
  have ok := base.above fill
  have fits : (t+g)*(d*a)+t*c+(d*k+1)*a ≤ (g+k+t)*b+y := by
    have room := ha.atStep
    rw [side]
    ring_nf at room ⊢
    omega
  have cnt : (t+g)*((p+s)*d+1)*(a*b)+top.w*top.h =
      (d*(p+s)*(g+k+t)+(p+s)+t+g)*(a*b) := by
    dsimp [top]
    ring
  rw [cnt] at ok
  exact (ok.enlarge le_rfl fits).sound (by omega) (by omega)

/-- Gain g is the lesser of q and the floor with denominator p+1. -/
theorem balanced_lower {q y : ℕ} (wa : Wall a c (p+s) x p) (ha : Wall a c (q+t) y q)
    (hd : 0<d) (hc : c<a) (pos : 0<c) (side : b=d*a+c) :
    RealPacks ((p+s)*b+x) ((q+t)*b+y) a b
      (d*(p+s)*(q+t)+(p+s)+t+min q (s*t/(p+1))) := by
  apply base_lower wa ha hd hc pos side (min_le_left _ _)
  exact le_trans (Nat.mul_le_mul_left _ (min_le_right _ _)) (Nat.mul_div_le _ _)

#print axioms array
#print axioms balanced_lower

end PalletLoading.OneChange
