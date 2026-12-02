import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Replay with Lean 4.19.0 and mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Run `lake env lean /path/to/CyclicDirections.lean` in a project with the
pinned mathlib and the imported modules built.
-/

set_option autoImplicit false

namespace DegreeFourSlopes.CyclicDirections

private def doubleInteger (m : Nat) : ℤ →+ ZMod (2 * m) where
  toFun z := 2 * (z : ZMod (2 * m))
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

/-- The well-defined injective doubling map from the index group of one
part to the exponent group of the full polygon. -/
def double (m : Nat) : ZMod m →+ ZMod (2 * m) :=
  ZMod.lift m ⟨doubleInteger m, by
    change 2 * ((m : ℤ) : ZMod (2 * m)) = 0
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] using
      (ZMod.natCast_self (2 * m))⟩

theorem double_intCast (m : Nat) (z : ℤ) :
    double m (z : ZMod m) = 2 * (z : ZMod (2 * m)) := by
  simp [double, doubleInteger]

theorem double_injective (m : Nat) : Function.Injective (double m) := by
  unfold double
  apply (ZMod.lift_injective m).mpr
  intro z hz
  change 2 * (z : ZMod (2 * m)) = 0 at hz
  have hz' : ((2 * z : ℤ) : ZMod (2 * m)) = 0 := by simpa using hz
  have hd : 2 * (m : ℤ) ∣ 2 * z := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * z) (2 * m)).mp hz'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hd

def left (m : Nat) (i : ZMod m) : ZMod (2 * m) :=
  double m i

def right (m : Nat) (j : ZMod m) : ZMod (2 * m) :=
  1 - double m j

def parity (m : Nat) : ZMod (2 * m) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)

theorem parity_left (m : Nat) (i : ZMod m) : parity m (left m i) = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  unfold left
  have hTwo : parity m (2 : ZMod (2 * m)) = 0 := by
    calc
      _ = parity m (1 + 1) := congrArg (parity m)
        (show (1 + 1 : ZMod (2 * m)) = 2 from one_add_one_eq_two).symm
      _ = (1 + 1 : ZMod 2) := by rw [map_add, map_one]
      _ = 0 := by decide
  rw [double_intCast, map_mul, hTwo, zero_mul]

theorem parity_right (m : Nat) (j : ZMod m) : parity m (right m j) = 1 := by
  have he := parity_left m j
  unfold left at he
  simp [right, he]

theorem left_injective (m : Nat) : Function.Injective (left m) :=
  double_injective m

theorem right_injective (m : Nat) : Function.Injective (right m) := by
  intro j k h
  apply double_injective m
  exact (sub_right_inj.mp h)

theorem left_ne_right (m : Nat) (i j : ZMod m) : left m i ≠ right m j := by
  intro h
  have hp := congrArg (parity m) h
  rw [parity_left, parity_right] at hp
  exact (by decide : (0 : ZMod 2) ≠ 1) hp

/-- Doubling and the complementary odd parametrization cover all exponents. -/
theorem left_or_right (m : Nat) (x : ZMod (2 * m)) :
    (∃ i, left m i = x) ∨ (∃ j, right m j = x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have hz := Int.emod_add_ediv z 2
  have hrem : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hrem with h | h
  · left
    refine ⟨((z / 2 : ℤ) : ZMod m), ?_⟩
    unfold left
    rw [double_intCast]
    rw [h, zero_add] at hz
    simpa using congrArg (fun z : ℤ => (z : ZMod (2 * m))) hz
  · right
    refine ⟨((-(z / 2) : ℤ) : ZMod m), ?_⟩
    unfold right
    rw [double_intCast]
    rw [h] at hz
    have hz' : 1 - 2 * -(z / 2) = z := by omega
    simpa using congrArg (fun z : ℤ => (z : ZMod (2 * m))) hz'

def reflection (m : Nat) (s x : ZMod (2 * m)) : ZMod (2 * m) := s - x

theorem reflection_involutive (m : Nat) (s : ZMod (2 * m)) :
    Function.Involutive (reflection m s) := by
  intro x
  unfold reflection
  abel

/-- With left and right exponents 2i and 1−2j, the chord exponent sum
is the odd label 1+2(i−j). -/
theorem exponent_sum (m : Nat) (i j : ZMod m) :
    left m i + right m j = 1 + double m (i - j) := by
  simp only [left, right, map_sub]
  abel

def oddLabel (m : Nat) (k : ZMod m) : ZMod (2 * m) :=
  1 + double m k

theorem oddLabel_parity (m : Nat) (k : ZMod m) :
    parity m (oddLabel m k) = 1 := by
  have he := parity_left m k
  unfold left at he
  simp [oddLabel, he]

/-- Every exponent of odd parity has the label 1+2k for some k. -/
theorem oddLabel_exists (m : Nat) (s : ZMod (2 * m)) (hs : parity m s = 1) :
    ∃ k, oddLabel m k = s := by
  rcases left_or_right m s with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [parity_left] at hs
    exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) hs)
  · exact ⟨-j, by simp [oddLabel, right, sub_eq_add_neg]⟩

theorem exponent_sum_iff (m : Nat) (i j k : ZMod m) :
    left m i + right m j = oddLabel m k ↔ i - j = k := by
  rw [exponent_sum]
  unfold oddLabel
  constructor
  · intro h
    exact double_injective m (add_left_cancel h)
  · intro h
    rw [h]

/-- The matching of odd label 1+2k pairs left index i with right index i−k. -/
theorem reflection_left (m : Nat) (k i : ZMod m) :
    reflection m (oddLabel m k) (left m i) = right m (i - k) := by
  simp only [reflection, oddLabel, left, right, map_sub]
  abel

theorem reflection_right (m : Nat) (k j : ZMod m) :
    reflection m (oddLabel m k) (right m j) = left m (j + k) := by
  simp only [reflection, oddLabel, left, right, map_add]
  abel

theorem odd_reflection_no_fixed_vertex (m : Nat) (k : ZMod m) (x : ZMod (2 * m)) :
    reflection m (oddLabel m k) x ≠ x := by
  rcases left_or_right m x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [reflection_left]
    exact (left_ne_right m i (i - k)).symm
  · rw [reflection_right]
    exact left_ne_right m (j + k) j

theorem odd_reflection_involutive_no_fixed (m : Nat) (s : ZMod (2 * m))
    (hs : parity m s = 1) :
    Function.Involutive (reflection m s) ∧ ∀ x, reflection m s x ≠ x := by
  obtain ⟨k, rfl⟩ := oddLabel_exists m s hs
  exact ⟨reflection_involutive m _, odd_reflection_no_fixed_vertex m k⟩

/-- A two-edge walk of odd labels k,l translates the left index by l−k. -/
theorem two_reflections_left (m : Nat) (k l i : ZMod m) :
    reflection m (oddLabel m l) (reflection m (oddLabel m k) (left m i)) =
      left m (i + (l - k)) := by
  rw [reflection_left, reflection_right]
  congr 1
  abel

section PolygonWitnesses

/-- Ordinary nonnegative representatives of the exponents for left and
right vertices in the regular 2m-gon. -/
def leftIndex (i : Nat) : Nat := 2 * i

def rightIndex (m j : Nat) : Nat := (2 * m + 1 - 2 * j) % (2 * m)

def chordLabel (m i j : Nat) : Nat :=
  (leftIndex i + rightIndex m j) % (2 * m)

private theorem double_natCast (m i : Nat) :
    double m (i : ZMod m) = 2 * (i : ZMod (2 * m)) := by
  simpa using double_intCast m (i : ℤ)

theorem leftIndex_cast (m i : Nat) :
    (leftIndex i : ZMod (2 * m)) = left m (i : ZMod m) := by
  simp [leftIndex, left, double_natCast]

theorem rightIndex_cast (m j : Nat) (h : j < m) :
    (rightIndex m j : ZMod (2 * m)) = right m (j : ZMod m) := by
  unfold rightIndex
  rw [ZMod.natCast_mod, Nat.cast_sub (show 2 * j ≤ 2 * m + 1 by omega), Nat.cast_add,
    ZMod.natCast_self, zero_add]
  simp [right, double_natCast]

theorem chordLabel_cast (m i j : Nat) (h : j < m) :
    (chordLabel m i j : ZMod (2 * m)) =
      oddLabel m ((i : ZMod m) - (j : ZMod m)) := by
  unfold chordLabel oddLabel
  rw [ZMod.natCast_mod, Nat.cast_add, leftIndex_cast, rightIndex_cast m j h, exponent_sum]

def completeBipartite (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

def crownFive : List (Nat × Nat) :=
  (completeBipartite 5).filter fun (i, j) => i ≠ j

def chordLabels (m : Nat) (edges : List (Nat × Nat)) : List Nat :=
  (edges.map fun (i, j) => chordLabel m i j).eraseDups

/-- The octagonal complete bipartite drawing uses all four odd labels. -/
theorem octagon_K44 :
    (chordLabels 4 (completeBipartite 4)).Perm [1, 3, 5, 7] := by decide +kernel

/-- The 5-crown uses four labels in the decagon, missing the matching of
label 1 because the equal-index edges have been removed. -/
theorem decagon_crown :
    (chordLabels 5 crownFive).Perm [3, 5, 7, 9] := by decide +kernel

/-- In the same decagonal palette the complete bipartite drawing uses all
five odd labels. The four crown directions belong to this palette. -/
theorem decagon_shared_palette :
    (chordLabels 5 (completeBipartite 4)).Perm [1, 3, 5, 7, 9] ∧
    ((chordLabels 5 (completeBipartite 4) ++ chordLabels 5 crownFive).eraseDups).Perm
      [1, 3, 5, 7, 9] := by decide +kernel

end PolygonWitnesses

end DegreeFourSlopes.CyclicDirections

#print axioms DegreeFourSlopes.CyclicDirections.double_injective
#print axioms DegreeFourSlopes.CyclicDirections.left_or_right
#print axioms DegreeFourSlopes.CyclicDirections.exponent_sum_iff
#print axioms DegreeFourSlopes.CyclicDirections.odd_reflection_involutive_no_fixed
#print axioms DegreeFourSlopes.CyclicDirections.two_reflections_left

#print axioms DegreeFourSlopes.CyclicDirections.octagon_K44
#print axioms DegreeFourSlopes.CyclicDirections.decagon_crown
#print axioms DegreeFourSlopes.CyclicDirections.decagon_shared_palette

namespace DegreeFourSlopes.HarmonicCrownWall

abbrev Point := Int × Int
abbrev PartialPlacement := List (Nat × Point)

def harmonicDirections : List Point := [(1, 0), (0, 1), (1, 1), (1, -1)]

def delta (p q : Point) : Point := (q.1 - p.1, q.2 - p.2)

def det (p q : Point) : Int := p.1 * q.2 - p.2 * q.1

def edge (u v : Nat) : Bool :=
  if u < 5 then v ≥ 5 && v ≠ u + 5
  else v < 5 && u ≠ v + 5

def slope (p q : Point) : Option Nat :=
  let ⟨x, y⟩ := delta p q
  if y = 0 then some 0
  else if x = 0 then some 1
  else if x = y then some 2
  else if x = -y then some 3 else none

def between (p q r : Point) : Bool :=
  let ⟨x, y⟩ := delta p r
  let ⟨u, v⟩ := delta q r
  x * u + y * v < 0 && det (delta p q) (x, y) = 0

def intersections (p q : Point) : List Point :=
  harmonicDirections.flatMap fun d => harmonicDirections.filterMap fun e =>
    let den := det d e
    let num := det (delta p q) e
    if den = 0 || num % den ≠ 0 then none
    else
      let scale := num / den
      some (p.1 + scale * d.1, p.2 + scale * d.2)

def pairs {A : Type} : List A → List (A × A)
  | [] => []
  | a :: as => as.map (fun b => (a, b)) ++ pairs as

def candidates (neighbors : PartialPlacement) : List Point :=
  ((pairs (neighbors.take 3)).flatMap fun (a, b) => intersections a.2 b.2).eraseDups

def admissible (i : Nat) (p : Point) (placed neighbors : PartialPlacement) : Bool :=
  !(placed.any fun (_, q) => p == q) &&
  let labels := neighbors.map fun (_, q) => slope p q
  labels.all Option.isSome &&
  (if i < 4 then labels.eraseDups.length == labels.length else true) &&
  neighbors.all (fun (j, q) =>
    (if j < 4 then
      placed.all (fun (k, r) => !(edge j k) || slope p q != slope q r)
    else true) &&
    placed.all (fun (_, r) => !between p q r)) &&
  (pairs placed).all (fun (a, b) => !(edge a.1 b.1) || !between a.2 b.2 p)

def search : List Nat → PartialPlacement → Bool
  | [], _ => true
  | i :: todo, placed =>
    let neighbors := placed.filter (fun (j, _) => edge i j)
    (candidates neighbors).any fun p =>
      admissible i p placed neighbors && search todo (placed ++ [(i, p)])

def horizontalAnchors : PartialPlacement := [(0, (0, 0)), (1, (256, 0))]

def unplaced : List Nat := [7, 8, 9, 2, 3, 5, 6, 4]

/-- The first extension has six admissible positions on this boundary wall. -/
theorem first_extension_count :
    ((candidates horizontalAnchors).filter fun p =>
      admissible 7 p horizontalAnchors horizontalAnchors).length = 6 := by decide +kernel

/-- Exhaust just the normalized wall with two horizontal anchors. The
normalization, corner hypotheses, and coverage of the other walls and
open intervals are outside this finite check. -/
theorem horizontal_wall_exhausted : search unplaced horizontalAnchors = false := by native_decide

end DegreeFourSlopes.HarmonicCrownWall

#print axioms DegreeFourSlopes.HarmonicCrownWall.first_extension_count
#print axioms DegreeFourSlopes.HarmonicCrownWall.horizontal_wall_exhausted
