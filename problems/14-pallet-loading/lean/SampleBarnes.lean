import SampleTable
import SupportUnits

/-! The joint sample tables imply all independent modular area bounds.
The two cases below use complementary triples of the four neighboring
crossings. All coefficients are natural numbers. -/

namespace PalletLoading.Support.Sampling
open AxisChange Lines

variable {W H u v k l m X Y p q r s a b c d A B : ℕ}

/-- Marginals of two samples of period m. Pair them so that as few
offsets as possible give the larger size on both axes. -/
private theorem average (hr : r<m) (hs : s<m)
    (x : A≤(m-r)*a+r*b) (y : B≤(m-s)*c+s*d)
    (ac : a+c≤p*q) (ad : a+d≤p*(q+1))
    (bc : b+c≤(p+1)*q) (bd : b+d≤(p+1)*(q+1)) :
    (A+B)*m+min (r*s) ((m-r)*(m-s)) ≤ (p*m+r)*(q*m+s) := by
  rcases le_total (r+s) m with low|high
  · obtain ⟨e,hm⟩ := Nat.exists_eq_add_of_le low
    rw [show m-r=s+e by omega] at x
    rw [show m-s=r+e by omega] at y
    have total : A+B ≤ e*(p*q)+r*((p+1)*q)+s*(p*(q+1)) := by
      linarith only [x,y,Nat.mul_le_mul_left e ac,Nat.mul_le_mul_left r bc,
        Nat.mul_le_mul_left s ad]
    apply (Nat.add_le_add (Nat.mul_le_mul_right m total) (min_le_left _ _)).trans
    exact le_of_eq (by rw [hm]; ring)
  · generalize hi : m-r=i at x ⊢
    generalize hj : m-s=j at y ⊢
    let e := r+s-m
    have re : r=j+e := by unfold e; omega
    have se : s=i+e := by unfold e; omega
    have me : m=i+j+e := by unfold e; omega
    rw [re] at x
    rw [se] at y
    have total : A+B ≤ i*(p*(q+1))+j*((p+1)*q)+e*((p+1)*(q+1)) := by
      linarith only [x,y,Nat.mul_le_mul_left i ad,Nat.mul_le_mul_left j bc,
        Nat.mul_le_mul_left e bd]
    apply (Nat.add_le_add (Nat.mul_le_mul_right m total) (min_le_right _ _)).trans
    exact le_of_eq (by rw [me,re,se]; ring)

private theorem floor_wall (hu : 0<u) (hv : 0<v) (hm : 0<m) (z : ℕ) :
    W/u ≤ wall W u v m z/m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  have f : FitsInto W u v (wall W u v m z) m z := (wall_le_iff hu hv).mp le_rfl
  simpa using f (W/u) 0 (by simpa using Nat.div_mul_le_self W u)

/-- The modular loss is recovered for every independent pair of scales. -/
theorem Table.units (hu : 0<u) (hv : 0<v) (t : Table W H u v k l) :
    UnitTests W H u v k l := by
  obtain ⟨C,D,cross,x,y⟩ := t
  intro m z w hm
  let X := wall W u v m z
  let Y := wall H u v m w
  have hx : W/u≤X/m := floor_wall hu hv hm z
  have hy : H/u≤Y/m := floor_wall hu hv hm w
  have total := average (Nat.mod_lt X hm) (Nat.mod_lt Y hm)
    (a:=C (X/m)) (b:=C (X/m+1)) (c:=D (Y/m)) (d:=D (Y/m+1))
    (x m z hm) (y m w hm) (cross _ _ hx hy)
    (cross _ _ hx (hy.trans (Nat.le_succ _)))
    (cross _ _ (hx.trans (Nat.le_succ _)) hy)
    (cross _ _ (hx.trans (Nat.le_succ _)) (hy.trans (Nat.le_succ _)))
  have cancel (Z : ℕ) : Z/m*m+Z%m = Z := by
    rw [mul_comm (Z/m),Nat.div_add_mod]
  rw [cancel X,cancel Y] at total
  rw [show k*(z*m)+l*(m*w)=(k*z+l*w)*m by ring]
  exact total

theorem all_modular (hu : 0<u) (hv : 0<v)
    (a : Table W H u v k l) (b : Table W H v u l k) :
    Compatible W H u v k l :=
  (units_iff hu hv).mpr ⟨a.units hu hv,b.units hv hu⟩

#print axioms Table.units
#print axioms all_modular
end PalletLoading.Support.Sampling
