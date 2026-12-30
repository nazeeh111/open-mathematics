import FloorScaling

/-! The 1189 by 841 pallet and the smaller equivalent instance.
Equivalence refers to the complete sets of fitting length sums on both
axes, with the two side labels fixed. The implication in each direction
holds for every count and the original real positioning predicate. -/

namespace PalletLoading.Paper
open AxisChange

variable {A B u v n : ℕ}

def SameProfiles (W H a b A B u v : ℕ) : Prop :=
  (∀ i j : ℕ, i*a+j*b≤W ↔ i*u+j*v≤A) ∧
  (∀ i j : ℕ, i*a+j*b≤H ↔ i*u+j*v≤B)

theorem down (p : RealPacks 1189 841 37 26 n) : RealPacks 868 614 27 19 n :=
  Scaling.rational 19 (by decide : 0<26) p

theorem up (p : RealPacks 868 614 27 19 n) : RealPacks 1189 841 37 26 n :=
  Scaling.rational 37 (by decide : 0<27) p

/-- The two maps round separately. Only the four lengths must return
to their original values, not the positions of individual rectangles. -/
theorem same_count (n : ℕ) :
    RealPacks 1189 841 37 26 n ↔ RealPacks 868 614 27 19 n :=
  ⟨down,up⟩

theorem equivalent : SameProfiles 1189 841 37 26 868 614 27 19 := by
  have w := Scaling.profiles 1189 37 26 19 (by decide : 0<26)
  have h := Scaling.profiles 841 37 26 19 (by decide : 0<26)
  have w' := Scaling.profiles 868 27 19 37 (by decide : 0<27)
  have h' := Scaling.profiles 614 27 19 37 (by decide : 0<27)
  exact ⟨fun i j => ⟨w i j,w' i j⟩,fun i j => ⟨h i j,h' i j⟩⟩

/-- The four comparisons on the longer wall force two strictly
positive integer margins. The last comparison uses the shorter wall. -/
theorem margins (same : SameProfiles 1189 841 37 26 A B u v) :
    17*v<12*u ∧ 7*u<10*v ∧ 23*u+13*v≤A ∧ 15*u+11*v≤B := by
  have f := (same.1 4 40).mp (by decide)
  have g : ¬16*u+23*v≤A := fun t => absurd ((same.1 16 23).mpr t) (by decide)
  have h := (same.1 23 13).mp (by decide)
  have i : ¬2*u+43*v≤A := fun t => absurd ((same.1 2 43).mpr t) (by decide)
  have j := (same.2 15 11).mp (by decide)
  omega

theorem basis (same : SameProfiles 1189 841 37 26 A B u v) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ u=10*x+17*y ∧ v=7*x+12*y := by
  have := margins same
  exact ⟨12*u-17*v,10*v-7*u,by omega⟩

/-- Simultaneous coordinatewise minimality among every integral
instance preserving both labeled sets of fitting pairs. -/
theorem least (same : SameProfiles 1189 841 37 26 A B u v) :
    868≤A ∧ 614≤B ∧ 27≤u ∧ 19≤v := by
  have := margins same
  obtain ⟨x,y,hx,hy,a,c⟩ := basis same
  omega

theorem minimum :
    SameProfiles 1189 841 37 26 868 614 27 19 ∧
    ∀ A B u v : ℕ, SameProfiles 1189 841 37 26 A B u v →
      868≤A ∧ 614≤B ∧ 27≤u ∧ 19≤v := ⟨equivalent,fun _ _ _ _ => least⟩

/-- The ordinary area test permits 1039, but the scaled board is
55 area units short of the requested coverage. -/
theorem shortage :
    1039*(37*26)≤1189*841 ∧ 868*614+55=1039*(27*19) := by decide

theorem upper (p : RealPacks 1189 841 37 26 n) : n≤1038 := by
  have bound : n*(27*19)≤868*614 := Scaling.area 19 (by decide : 0<26) p
  omega

theorem no_1039 : ¬RealPacks 1189 841 37 26 1039 :=
  fun p => absurd (upper p) (by decide)

/-- On A1, the scale 10/37 is a strict relaxation on the long wall. -/
theorem strict_A1 :
    FitsInto 841 37 26 227 10 7 ∧ ¬FitsInto 227 10 7 841 37 26 :=
  ⟨Scaling.profiles 841 37 26 10 (by decide : 0<37),
    fun t => absurd (t 1 31 (by decide)) (by decide)⟩

/-- The six other A-series cases where ordinary area leaves slack. -/
theorem other_bounds (n : ℕ) :
    (RealPacks 1189 841 74 52 n → n≤258) ∧
    (RealPacks 1189 841 52 37 n → n≤516) ∧
    (RealPacks 841 594 52 37 n → n≤258) ∧
    (RealPacks 841 594 37 26 n → n≤518) ∧
    (RealPacks 594 420 52 37 n → n≤128) ∧
    (RealPacks 594 420 37 26 n → n≤258) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h
  · have : n*(10*7)≤160*113 := Scaling.area 5 (by decide : 0<37) h
    omega
  · have : n*(7*5)≤160*113 := Scaling.area 5 (by decide : 0<37) h
    omega
  · have : n*(7*5)≤113*80 := Scaling.area 5 (by decide : 0<37) h
    omega
  · have : n*(10*7)≤227*160 := Scaling.area 10 (by decide : 0<37) h
    omega
  · have : n*(7*5)≤80*56 := Scaling.area 5 (by decide : 0<37) h
    omega
  · have : n*(10*7)≤160*113 := Scaling.area 10 (by decide : 0<37) h
    omega

#print axioms same_count
#print axioms minimum
#print axioms upper
#print axioms no_1039
#print axioms strict_A1
#print axioms other_bounds
end PalletLoading.Paper
