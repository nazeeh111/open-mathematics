import SupportBits

/-! Strictly positive certificates. A single choice of replacement
lengths enforces each orientation cap. This removes tests with a zero
side without taking limits or adding fields to a certificate. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b k l m z w M N : ℕ}

/-- The image M of the long side on the first axis is too expensive
for even one extra tile. The other three images are all one. -/
theorem positive_cap (ha : 0<a) (order : a≤b) (large : W/a*(H/a)<M)
    (test : Pass W H a b k l 1 M 1) :
    k ≤ W/b*(H/a) := by
  have hb : 0<b := ha.trans_le order
  have x : wall W a b 1 M ≤ W/a+W/b*M := by
    apply (wall_le_iff ha hb).mpr
    intro i j fit
    rw [mul_one]
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le ha).mpr (by omega))
      (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hb).mpr (by omega)))
  have y : wall H a b 1 1 ≤ H/a := by
    apply (wall_le_iff ha hb).mpr
    intro i j fit
    rw [mul_one,mul_one,Nat.le_div_iff_mul_le ha,add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ order) _).trans fit
  unfold Pass at test
  have cost := test.trans (Nat.mul_le_mul x y)
  rw [show (W/a+W/b*M)*(H/a)=W/a*(H/a)+W/b*(H/a)*M by ring,mul_one] at cost
  by_contra bad
  have g := Nat.mul_le_mul_right M (show W/b*(H/a)+1≤k by omega)
  rw [add_mul,one_mul] at g
  omega

/-- The two concrete positive tests in the paper suffice for both
caps, including square tiles and instances with a short board wall. -/
theorem positive_caps (ha : 0<a) (order : a≤b)
    (horizontal : Pass W H a b k l 1 (W*H+1) 1)
    (vertical : Pass W H a b k l 1 1 (W*H+1)) :
    k ≤ W/b*(H/a) ∧ l ≤ W/a*(H/b) := by
  have size : W/a*(H/a)<W*H+1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  refine ⟨positive_cap ha order size horizontal,?_⟩
  rw [mul_comm (W/a)]
  exact positive_cap ha order (by rw [mul_comm (H/a)]; exact size) vertical.turn

/-- A vanished ratio leaves at most the cost of a single orientation.
It is bounded by its pure grid. -/
private theorem zero_right (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (cap : k≤W/b*(H/a)) : Pass W H a b k l m z 0 := by
  have x : W/b*z ≤ wall W a b m z := by
    have h : FitsInto W a b (wall W a b m z) m z := (wall_le_iff ha hb).mp le_rfl
    simpa using h 0 (W/b) (by simpa using Nat.div_mul_le_self W b)
  have y : H/a*m ≤ wall H a b m 0 := by
    have h : FitsInto H a b (wall H a b m 0) m 0 := (wall_le_iff ha hb).mp le_rfl
    simpa using h (H/a) 0 (by simpa using Nat.div_mul_le_self H a)
  apply enlarge hm x y
  simp only [bar,Nat.mul_mod_left,mul_zero,min_eq_left (Nat.zero_le _),add_zero]
  exact (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

/-- Normalized probes using a as the selected unit on each axis, with
all three parameters strictly positive and bounded by N. -/
def PositiveUnits (W H a b k l N : ℕ) : Prop :=
  ∀ m z w, 0<m → 0<z → 0<w → m≤N → z≤N → w≤N → Pass W H a b k l m z w

/-- The coefficient estimate for both axes also bounds either count
once the caps hold, independently of the requested total. -/
def scaleSize (W H : ℕ) := W*W+W+(H*H+H)+1

def signSize (W H : ℕ) :=
  let D := scaleSize W H
  2*(D*D)+D

/-- A single size bound for representatives of all the sign patterns
used in the transfer of a failed normalized test. -/
def Represents (W H N : ℕ) : Prop :=
  ∀ x y m : ℕ, 0<m → ∃ Z V M : ℕ, 0<M ∧ M≤N ∧ Z≤N ∧ V≤N ∧
    Rays.Same (signSize W H) x y m Z V M

private theorem area_lt_size (W H : ℕ) : W*H<scaleSize W H := by
  unfold scaleSize
  rcases le_total W H with h|h
  · have := Nat.mul_le_mul_right H h
    omega
  · have := Nat.mul_le_mul_left W h
    omega

private theorem room (W H : ℕ) : scaleSize W H ≤ radius W H 0 := by
  let D := scaleSize W H
  let B := 2*(D*D)+D
  let C := 2*(B*B)
  let S := C*(C+1)+1
  calc
    _ ≤ B := Nat.le_add_left _ _
    _ ≤ B*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2*(B*S) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 2*(B*S)*(B+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ radius W H 0 := Nat.le_succ _

private theorem representatives (W H : ℕ) : Represents W H (radius W H 0) := by
  intro x y m hm
  let B := signSize W H
  have pos : 1≤(B:ℤ) := by
    have tiny : 1≤scaleSize W H := Nat.succ_pos _
    have large : scaleSize W H≤B := Nat.le_add_left _ _
    exact_mod_cast tiny.trans large
  have size : (radius W H 0:ℤ)=Rays.limit B := by
    unfold radius Rays.limit B signSize scaleSize
    push_cast
    simp only [add_zero]
  obtain ⟨Z,V,M,zp,zu,vp,vu,mp,mu,s⟩ := Rays.two (x:=(x:ℤ)) (y:=(y:ℤ)) (m:=(m:ℤ))
    pos (by omega) (by omega) (by omega)
  refine ⟨Z.toNat,V.toNat,M.toNat,by omega,by omega,by omega,by omega,?_⟩
  rw [show (Z.toNat:ℤ)=Z by omega,show (V.toNat:ℤ)=V by omega,
    show (M.toNat:ℤ)=M by omega]
  exact s

private theorem PositiveUnits.caps (ha : 0<a) (order : a≤b) (size : W*H+1≤N)
    (p : PositiveUnits W H a b k l N) :
    k ≤ W/b*(H/a) ∧ l ≤ W/a*(H/b) := by
  have one : 1≤N := by omega
  exact positive_caps ha order (p _ _ _ (by decide) (Nat.succ_pos _) (by decide) one size one)
    (p _ _ _ (by decide) (by decide) (Nat.succ_pos _) one one size)

/-- The two caps recover all tests on the coordinate axes. For the
other ratios the small representative may lie on either axis. -/
private theorem PositiveUnits.full (ha : 0<a) (hb : 0<b) (rep : Represents W H N)
    (first : k≤W/b*(H/a)) (second : l≤W/a*(H/b))
    (p : PositiveUnits W H a b k l N) :
    UnitTests W H a b k l := by
  have bounded (m z w : ℕ) (hm : 0<m) (sm : m≤N)
      (sz : z≤N) (sw : w≤N) : Pass W H a b k l m z w := by
    rcases Nat.eq_zero_or_pos w with rfl|hw
    · exact zero_right ha hb hm first
    rcases Nat.eq_zero_or_pos z with rfl|hz
    · rw [mul_comm (W/a)] at second
      exact (zero_right (z:=w) ha hb hm second).turn
    exact p m z w hm hz hw sm sz sw
  intro m z w hm
  apply clip ha hb hm first second
  by_contra bad
  let x := min z (W*m)
  let y := min w (H*m)
  have hk := first.trans (Nat.mul_le_mul (Nat.div_le_self W b) (Nat.div_le_self H a))
  have hl := second.trans (Nat.mul_le_mul (Nat.div_le_self W a) (Nat.div_le_self H b))
  have area := (area_lt_size W H).le
  obtain ⟨Z,V,M,mp,mu,zu,vu,sig⟩ := rep x y m hm
  exact fail_transfer (D:=scaleSize W H) ha hb hm mp sig (min_le_right _ _) (min_le_right _ _)
    (by unfold scaleSize; omega) (by unfold scaleSize; omega)
    (hk.trans area) (hl.trans area) bad (bounded _ _ _ mp mu zu vu)

/-- Both label systems, positive ratios only. The same finite size
suffices for either ordering of the input sides and all totals. -/
theorem Represents.positive_units (rep : Represents W H N) (size : scaleSize W H≤N)
    (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ PositiveUnits W H a b k l N ∧ PositiveUnits W H b a l k N := by
  rw [units_iff ha hb]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun m z w hm _ _ _ _ _ => p m z w hm,
      fun m z w hm _ _ _ _ _ => q m z w hm⟩
  rintro ⟨p,q⟩
  have enough : W*H+1≤N := (area_lt_size W H).trans_le size
  have caps : k≤W/b*(H/a) ∧ l≤W/a*(H/b) := by
    rcases le_total a b with ab|ba
    · exact p.caps ha ab enough
    · exact (q.caps hb ba enough).symm
  exact ⟨p.full ha hb rep caps.1 caps.2,q.full hb ha rep caps.2 caps.1⟩

theorem positive_bound (W H : ℕ) :
    Represents W H (radius W H 0) ∧ scaleSize W H ≤ radius W H 0 :=
  ⟨representatives W H,room W H⟩

theorem positive_units_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ PositiveUnits W H a b k l (radius W H 0) ∧
      PositiveUnits W H b a l k (radius W H 0) :=
  (representatives W H).positive_units (room W H) ha hb

#print axioms positive_cap
#print axioms positive_caps
#print axioms Represents.positive_units
#print axioms positive_bound
#print axioms positive_units_iff
end PalletLoading.Support
