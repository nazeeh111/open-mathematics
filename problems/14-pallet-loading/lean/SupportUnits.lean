import SupportChecker

/-! Reduction to one distinguished side of the tile. A probe sending
the side a to the common unit uses two independently chosen ratios for b.
Using both choices of distinguished side suffices even for probes that
use an arbitrary multiple of the modulus on either side of each shape. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b k l X Y u v r s m c d : ℕ}

private theorem residues (hm : 0<m) (hc : 0<c) (X : ℕ) :
    X%m ≤ X%(m*c) ∧ m-X%m ≤ m*c-X%(m*c) := by
  let t := X%(m*c)
  have h : t<m*c := Nat.mod_lt _ (Nat.mul_pos hm hc)
  have e : t%m=X%m := Nat.mod_mod_of_dvd X (dvd_mul_right m c)
  have g : t/m+1 ≤ c := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm c m])
  have f := Nat.mul_le_mul_left m g
  rw [Nat.mul_succ] at f
  have q := Nat.div_add_mod t m
  have := Nat.mod_le t m
  omega

/-- On scaling the axes by d and c, raising the modulus to m*c*d
can only strengthen the loss after division by the area scale c*d. -/
theorem scale_bar (hm : 0<m) (hc : 0<c) (hd : 0<d) (X Y : ℕ) :
    bar X Y m * (c*d) ≤ bar (X*d) (Y*c) (m*c*d) := by
  have x := residues hm hc X
  have y := residues hm hd Y
  have eq : m*c*d=m*d*c := by ring
  have ey : (Y*c)%(m*c*d) = Y%(m*d)*c := by rw [eq,Nat.mul_mod_mul_right]
  have ty : m*c*d-(Y*c)%(m*c*d)=(m*d-Y%(m*d))*c := by rw [ey,eq,Nat.sub_mul]
  have tx : m*c*d-(X*d)%(m*c*d)=(m*c-X%(m*c))*d := by
    rw [Nat.mul_mod_mul_right,Nat.sub_mul]
  unfold bar
  apply le_min
  · refine (Nat.mul_le_mul_right _ (min_le_left _ _)).trans ?_
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul x.1 y.1)).trans ?_
    rw [ey,Nat.mul_mod_mul_right]
    exact le_of_eq (by ring)
  · refine (Nat.mul_le_mul_right _ (min_le_right _ _)).trans ?_
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul x.2 y.2)).trans ?_
    rw [tx,ty]
    exact le_of_eq (by ring)

/-- The original side a becomes the unit, represented by denominator
m. The original side b becomes z/m horizontally and w/m vertically. -/
def UnitTests (W H a b k l : ℕ) : Prop :=
  ∀ m z w : ℕ, 0<m →
    k*(z*m)+l*(m*w)+bar (wall W a b m z) (wall H a b m w) m ≤
      wall W a b m z * wall H a b m w

theorem UnitTests.test (p : UnitTests W H a b k l) (ha : 0<a) (hb : 0<b)
    (hm : 0<m) (x : FitsInto W a b X m v) (y : FitsInto H a b Y m s) :
    k*(v*m)+l*(m*s)+bar X Y m ≤ X*Y :=
  enlarge hm ((wall_le_iff ha hb).mpr x) ((wall_le_iff ha hb).mpr y) (p m v s hm)

/-- A finite choice of ratios already imposes the pure orientation cap. -/
theorem UnitTests.cap (p : UnitTests W H a b k l) (ha : 0<a) (hb : 0<b) :
    k ≤ W/b*(H/a) := by
  let D := W/a*(H/a)+1
  have x : FitsInto W a b (W/a+W/b*D) 1 D := by
    intro i j f
    rw [mul_one]
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le ha).mpr (by omega))
      (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hb).mpr (by omega)))
  have y : FitsInto H a b (H/a) 1 0 := by
    intro i j f
    rw [mul_one,mul_zero,add_zero]
    exact (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have h := p.test ha hb (by decide) x y
  simp only [mul_one,mul_zero,add_zero] at h
  rw [show (W/a+W/b*D)*(H/a)=W/a*(H/a)+W/b*(H/a)*D by ring] at h
  by_contra bad
  have g := Nat.mul_le_mul_right D (show W/b*(H/a)+1≤k by omega)
  rw [add_mul,one_mul] at g
  omega

private theorem scale (x : FitsInto W a b X u v) (d : ℕ) :
    FitsInto W a b (X*d) (u*d) (v*d) := by
  intro i j ok
  simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right d (x i j ok)

/-- Normalize arbitrary positive multiples of m on opposite axes. -/
private theorem crossed (p : UnitTests W H a b k l) (ha : 0<a) (hb : 0<b)
    (hm : 0<m) (x : FitsInto W a b X u v) (y : FitsInto H a b Y r s)
    (hu : 0<u) (hr : 0<r) (a₁ : m∣u) (a₂ : m∣r) :
    k*(v*r)+l*(u*s)+bar X Y m ≤ X*Y := by
  obtain ⟨c,rfl⟩ := a₁
  obtain ⟨d,rfl⟩ := a₂
  have hc : 0<c := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hu; omega)
  have hd : 0<d := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hr; omega)
  have h := scale y c
  rw [show m*d*c=m*c*d by ring] at h
  have test := p.test ha hb (Nat.mul_pos hu hd) (scale x d) h
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hc hd)
  rw [add_mul]
  refine (add_le_add le_rfl (scale_bar hm hc hd X Y)).trans ?_
  calc
    _ = k*(v*d*(m*c*d))+l*(m*c*d*(s*c))+bar (X*d) (Y*c) (m*c*d) := by ring
    _ ≤ (X*d)*(Y*c) := test
    _ = _ := by ring

private theorem area (p : UnitTests W H a b k l) (ha : 0<a) (hb : 0<b)
    (x : FitsInto W a b X u v) (y : FitsInto H a b Y r s)
    (hu : 0<u) (hr : 0<r) : k*(v*r)+l*(u*s) ≤ X*Y := by
  have h := crossed p ha hb (by decide : 0<1) x y hu hr (one_dvd _) (one_dvd _)
  exact (Nat.le_add_right _ _).trans h

private theorem shorten (x : FitsInto W a b X u v) (i : m∣u) (j : m∣v) :
    FitsInto W a b (X/m*m) u v := by
  intro p q ok
  have e : m∣p*u+q*v := dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _)
  exact (Nat.div_mul_cancel e).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.div_le_div_right (x p q ok)))

private theorem alone (hm : 0<m) (cap : k≤W/b*(H/a))
    (x : FitsInto W a b X u v) (y : FitsInto H a b Y r s) (h : m∣v ∨ m∣r) :
    k*(v*r)+bar X Y m ≤ X*Y := by
  have f : W/b*v≤X := by simpa using x 0 (W/b) (by simpa using Nat.div_mul_le_self W b)
  have g : H/a*r≤Y := by simpa using y (H/a) 0 (by simpa using Nat.div_mul_le_self H a)
  apply enlarge hm f g
  have z : bar (W/b*v) (H/a*r) m=0 := by
    rcases h with h|h
    · simp [bar,Nat.mod_eq_zero_of_dvd (show m∣W/b*v from dvd_mul_of_dvd_right h _)]
    · simp [bar,Nat.mod_eq_zero_of_dvd (show m∣H/a*r from dvd_mul_of_dvd_right h _)]
  rw [z,add_zero]
  exact (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

/-- Two choices of distinguished side suffice. This includes zero
ratios, equal sides and moduli dividing two parallel sides. -/
theorem units_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ UnitTests W H a b k l ∧ UnitTests W H b a l k := by
  constructor
  · intro h
    constructor
    · intro m z w hm
      exact (compatible_iff ha hb).mp h ⟨m,z,m,w,m⟩
        ⟨hm,Or.inr dvd_rfl,Or.inl dvd_rfl⟩
    · intro m z w hm
      rw [add_comm (l*(z*m))]
      exact h _ _ _ _ _ _ m hm (exchange ((wall_le_iff hb ha).mp le_rfl))
        (exchange ((wall_le_iff hb ha).mp le_rfl)) (Or.inl dvd_rfl) (Or.inr dvd_rfl)
  · rintro ⟨p,q⟩ X Y u v r s m hm x y f t
    by_cases zero : u=0 ∨ s=0
    · have g := alone hm (p.cap ha hb) x y f
      rcases zero with e|e <;> simpa [e] using g
    by_cases nil : v=0 ∨ r=0
    · have g := alone hm (q.cap hb ha) (exchange x) (exchange y) t
      rcases nil with e|e <;> simpa [e] using g
    have up : 0<u := by omega
    have rp : 0<r := by omega
    rcases f with i|i <;> rcases t with j|j
    · have h := area p ha hb (shorten x j i) y up rp
      apply enlarge hm (Nat.div_mul_le_self X m) le_rfl
      simpa [bar] using h
    · rw [add_comm (k*(v*r))]
      exact crossed q hb ha hm (exchange x) (exchange y) (by omega) (by omega) i j
    · exact crossed p ha hb hm x y up rp j i
    · have h := area p ha hb x (shorten y i j) up rp
      apply enlarge hm le_rfl (Nat.div_mul_le_self Y m)
      simpa [bar] using h

#print axioms scale_bar
#print axioms UnitTests.cap
#print axioms units_iff
end PalletLoading.Support
