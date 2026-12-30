import SupportSample
import SupportCover
import SupportUnits

/-!
The exact loss of the modular area relaxation on the square of side 109.
All ten candidate splits from 66 through 75 survive every pair of
independent axis changes. Each fails the full-column equations.
-/

namespace PalletLoading.Support.Square109
open AxisChange Lines

variable {k l m z w X Y : ℕ}

/-- On a segment of possible splits, the greatest cost is at an endpoint. -/
private theorem endpoint (t : k+l=141) (lo : 66≤k) (e : z≤w) :
    k*z+l*w ≤ 66*z+75*w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  have s : d+l=75 := by omega
  rw [add_mul,← s,add_mul]
  have := Nat.mul_le_mul_left d e
  omega

/-- Assign the shorter side unit length. The fitting sums (12,2) and
(7,5) give the required cost bound at both endpoints. -/
private theorem base_seven (t : k+l=141) (lo : 66≤k) (hi : 66≤l) :
    UnitTests 109 109 7 12 k l := by
  intro m z w _
  let X := wall 109 7 12 m z
  let Y := wall 109 7 12 m w
  have x : FitsInto 109 7 12 X m z := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have y : FitsInto 109 7 12 Y m w := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have fx : 15*m≤X := by simpa using x 15 0 (by decide)
  have fy : 15*m≤Y := by simpa using y 15 0 (by decide)
  have a := x 12 2 (by decide)
  have b := x 7 5 (by decide)
  have c := y 12 2 (by decide)
  have d := y 7 5 (by decide)
  rw [show k*(z*m)+l*(m*w)=(k*z+l*w)*m by ring]
  apply lower_corner dvd_rfl fx fy
  rcases le_total z w with e|e
  · have := endpoint t lo e
    omega
  · have := endpoint ((add_comm l k).trans t) hi e
    omega

/-- With the longer side as unit the two fitting sums are (5,7)
and (2,12), in the new order. -/
private theorem base_twelve (t : k+l=141) (lo : 66≤k) (hi : 66≤l) :
    UnitTests 109 109 12 7 k l := by
  intro m z w _
  let X := wall 109 12 7 m z
  let Y := wall 109 12 7 m w
  have x : FitsInto 109 12 7 X m z := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have y : FitsInto 109 12 7 Y m w := (wall_le_iff (by decide) (by decide)).mp le_rfl
  have fx : 9*m≤X := by simpa using x 9 0 (by decide)
  have fy : 9*m≤Y := by simpa using y 9 0 (by decide)
  have a := x 5 7 (by decide)
  have b := x 2 12 (by decide)
  have c := y 5 7 (by decide)
  have d := y 2 12 (by decide)
  rw [show k*(z*m)+l*(m*w)=(k*z+l*w)*m by ring]
  apply lower_corner dvd_rfl fx fy
  rcases le_total z w with e|e
  · have := endpoint t lo e
    omega
  · have := endpoint ((add_comm l k).trans t) hi e
    omega

/-- The two walls of lengths 230 and 235 for modulus 15 give the sharp
limits. Their product is 54050, and the modular loss is 50. -/
theorem split_iff (t : k+l=141) :
    Compatible 109 109 7 12 k l ↔ 66≤k ∧ k≤75 := by
  constructor
  · intro h
    have a : FitsInto 109 7 12 230 15 25 :=
      (wall_le_iff (by decide) (by decide)).mp (by decide)
    have b : FitsInto 109 7 12 235 15 26 :=
      (wall_le_iff (by decide) (by decide)).mp (by decide)
    have f := h _ _ _ _ _ _ 15 (by decide) a b (Or.inr dvd_rfl) (Or.inl dvd_rfl)
    have g := h _ _ _ _ _ _ 15 (by decide) b a (Or.inr dvd_rfl) (Or.inl dvd_rfl)
    change k*375+l*390+50 ≤ 54050 at f
    change k*390+l*375+50 ≤ 54050 at g
    omega
  · rintro ⟨lo,hi⟩
    have h : 66≤l := by omega
    exact (units_iff (by decide) (by decide)).mpr
      ⟨base_seven t lo h,base_twelve ((add_comm l k).trans t) h lo⟩

/-- The modular area relaxation has optimum 141. The real optimum is 140. -/
theorem relaxed_count (n : ℕ) :
    (∃ k l, k+l=n ∧ Compatible 109 109 7 12 k l) ↔ n≤141 := by
  constructor
  · rintro ⟨k,l,t,h⟩
    have f := h 109 109 7 12 7 12 1 (by decide) (fun _ _ e => e) (fun _ _ e => e)
      (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
    omega
  · intro h
    by_cases small : n≤140
    · obtain ⟨o,_,p⟩ := compatible (by decide) (by decide) ((exact_count _).mpr small)
      exact ⟨_,_,split o,p⟩
    · exact ⟨66,75,by omega,(split_iff rfl).mpr ⟨by decide,by decide⟩⟩

theorem no_certificate : ¬∃ p q, verify 109 109 7 12 141 p q=true :=
  fun h => (verify_iff (by decide) (by decide)).mp h ((relaxed_count _).mpr le_rfl)

#print axioms split_iff
#print axioms relaxed_count
#print axioms no_certificate
end PalletLoading.Support.Square109
