import SupportChecker
import PaperLayout

/-! Two numerical comparisons for modular bounds. In the Cover IIIB
instance the common bound is 137, while two independent changes certify
the true optimum 136. On the 39 by 15 board a one-way change gives 27,
while the best rounded bound among equivalent instances is 28. -/

namespace PalletLoading.Support
open AxisChange Lines Grids Samples

variable {X Y u v m p q T : ℕ}

/-- At a corner (pu,qu) below the two wall lengths, the excess rectangle
covers the entire modular loss for any divisor of u. -/
theorem lower_corner (d : m∣u) (x : p*u≤X) (y : q*u≤Y)
    (h : T+p*q*u ≤ q*X+p*Y) : T*u+bar X Y m ≤ X*Y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le x
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
  have loss : bar (p*u+r) (q*u+s) m ≤ r*s := by
    apply (min_le_left _ _).trans
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d p),
      zero_add,Nat.mod_mod,Nat.add_mod (q*u) s,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d q),zero_add,Nat.mod_mod]
    exact Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)
  have balance : (p*u+r)*(q*u+s)+p*q*u*u=(q*(p*u+r)+p*(q*u+s))*u+r*s := by ring
  have cost := Nat.mul_le_mul_right u h
  rw [add_mul] at cost
  omega

namespace Cover

/-- Lower left coordinates, column count and row count for each grid. -/
private def wide (x y c r : ℕ) : Box := ⟨x,y,23*c,7*r⟩
private def tall (x y c r : ℕ) : Box := ⟨x,y,7*c,23*r⟩

/-- One 67-wide panel. The full packing uses two translated copies. -/
def panel : List Box :=
  [tall 0 42 3 1, wide 21 44 2 3, wide 0 0 1 6,
   tall 23 21 3 1, wide 44 23 1 3, wide 23 0 1 3,
   tall 46 0 3 1, tall 0 65 3 3, wide 21 65 2 10]

theorem panel_cert : Cert 67 135 7 23 9 (56*(7*23)) := by
  have a : ∀ p ∈ panel, Aligned 7 23 p := by simp [panel,tall,wide,Aligned]
  have b : ∀ p ∈ panel, Within 67 135 p := by simp [panel,tall,wide,Within]
  have c : panel.Pairwise Apart := by simp [panel,tall,wide,List.pairwise_cons,Apart]
  have e : (panel.map Weight).sum=56*(7*23) := by decide
  rw [← e]
  exact list_cert _ a b c

theorem twenty_grids : Cert 164 135 7 23 20 (136*(7*23)) := by
  have a : Cert 7 135 7 23 1 (5*(7*23)) :=
    one (tall 0 0 1 5) (Or.inl ⟨by decide,by decide⟩) ⟨by decide,by decide⟩
  have b : Cert 23 135 7 23 1 (19*(7*23)) :=
    one (wide 0 0 1 19) (Or.inr ⟨by decide,by decide⟩) ⟨by decide,by decide⟩
  exact (a.next b).next (panel_cert.next panel_cert)

/-- Clearing denominators 13 and 10 gives unit 130 for the side 23.
Clearing 2 and 3 gives unit 6 for the side 7. -/
def lower : Probe := ⟨40,130,39,130,130⟩
def upper : Probe := ⟨6,21,6,20,6⟩

/-- Each probe alone admits an interval. They disagree by one on the
number of tiles of width 23. -/
theorem conflict : lower.span 164 135 7 23 137 = (102,137) ∧
    upper.span 164 135 7 23 137 = (0,101) ∧
    verify 164 135 7 23 137 lower upper = true := by decide

theorem exact_count (n : ℕ) : RealPacks 164 135 7 23 n ↔ n≤136 := by
  constructor
  · intro h
    by_contra big
    exact verify_sound conflict.2.2 (restrict h (by omega))
  · exact restrict (twenty_grids.sound (by decide) (by decide))

/-- Every common modular change, with either orientation of the unit,
allows 137. These inequalities use only the original fitting pairs. -/
theorem all_common (d : m∣u ∨ m∣v) (w : FitsInto 164 7 23 X u v)
    (h : FitsInto 135 7 23 Y u v) : 137*(u*v)+bar X Y m ≤ X*Y := by
  have x := w 7 5 (by decide)
  have y := h 6 4 (by decide)
  have z := h 16 1 (by decide)
  rcases d with d|d
  · have a : 23*u≤X := by simpa using w 23 0 (by decide)
    have b : 19*u≤Y := by simpa using h 19 0 (by decide)
    rw [mul_comm u v,← mul_assoc]
    exact lower_corner d a b (by omega)
  · have a : 7*v≤X := by simpa using w 0 7 (by decide)
    have b : 5*v≤Y := by simpa using h 0 5 (by decide)
    rw [← mul_assoc]
    exact lower_corner d a b (by omega)

/-- With the common lengths 3 and 10 the bound is exactly 137,
even before rounding. The modulus is 10. -/
theorem attained : FitsInto 164 7 23 71 3 10 ∧ FitsInto 135 7 23 58 3 10 ∧
    137*(3*10)+bar 71 58 10 = 71*58 := by
  exact ⟨(wall_le_iff (by decide) (by decide)).mp (by decide),
    (wall_le_iff (by decide) (by decide)).mp (by decide),by decide⟩

end Cover

namespace ThirtyNine

/-- The change sending both sides to one preserves every fitting sum.
It admits eight copies of the second side, which did not fit before. -/
theorem one_way : FitsInto 39 4 5 9 1 1 ∧ FitsInto 15 4 5 3 1 1 ∧
    ¬FitsInto 9 1 1 39 4 5 ∧ 27*(1*1)+bar 9 3 1=9*3 := by
  exact ⟨(wall_le_iff (by decide) (by decide)).mp (by decide),
    (wall_le_iff (by decide) (by decide)).mp (by decide),
    fun back => absurd (back 0 8 (by decide)) (by decide),by decide⟩

theorem exact_count (n : ℕ) : RealPacks 39 15 4 5 n ↔ n≤27 := by
  constructor
  · intro h
    have bad : verify 39 15 4 5 28 ⟨1,1,1,1,1⟩ ⟨1,1,1,1,1⟩ = true := by decide
    by_contra big
    exact verify_sound bad (restrict h (by omega))
  · have grid : Cert 39 15 4 5 1 (27*(4*5)) :=
      one ⟨0,0,36,15⟩ (Or.inl ⟨by decide,by decide⟩) ⟨by decide,by decide⟩
    exact restrict (grid.sound (by decide) (by decide))

/-- The corner (9u,3u) suffices when m divides u. For a divisor of v,
use the shorter wall of length 3v, on which the modular loss vanishes. -/
theorem all_equivalent (hm : 0<m) (d : m∣u ∨ m∣v)
    (e : Paper.SameProfiles 39 15 4 5 X Y u v) :
    28*(u*v)+bar X Y m ≤ X*Y := by
  have x := (e.1 6 3).mp (by decide)
  have y := (e.2 0 3).mp (by decide)
  have z : ¬0*u+8*v≤X := fun ok => absurd ((e.1 0 8).mpr ok) (by decide)
  rcases d with d|d
  · have a : 9*u≤X := by simpa using (e.1 9 0).mp (by decide)
    have b : 3*u≤Y := by simpa using (e.2 3 0).mp (by decide)
    rw [mul_comm u v,← mul_assoc]
    exact lower_corner d a b (by omega)
  · apply enlarge hm le_rfl (show 3*v≤Y by omega)
    have loss : bar X (3*v) m=0 := by
      simp [bar,Nat.mod_eq_zero_of_dvd (show m∣3*v from dvd_mul_of_dvd_right d _)]
    rw [loss,add_zero,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The same fitting pairs at walls 87 and 33 give a rounded bound of
28 with lengths 9,11 and modulus 9. -/
theorem attained : Paper.SameProfiles 39 15 4 5 87 33 9 11 ∧
    (87*33-bar 87 33 9)/(9*11)=28 := by
  have f : FitsInto 39 4 5 87 9 11 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  have g : FitsInto 15 4 5 33 9 11 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  have r : FitsInto 87 9 11 39 4 5 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  have s : FitsInto 33 9 11 15 4 5 := (wall_le_iff (by decide) (by decide)).mp (by decide)
  exact ⟨⟨fun i j => ⟨f i j,r i j⟩,fun i j => ⟨g i j,s i j⟩⟩,by decide⟩

end ThirtyNine

#print axioms lower_corner
#print axioms Cover.panel_cert
#print axioms Cover.twenty_grids
#print axioms Cover.conflict
#print axioms Cover.exact_count
#print axioms Cover.all_common
#print axioms Cover.attained
#print axioms ThirtyNine.one_way
#print axioms ThirtyNine.exact_count
#print axioms ThirtyNine.all_equivalent
#print axioms ThirtyNine.attained
end PalletLoading.Support
