import ChainVerification

/-!
# Replays of binary chain certificates

The replay theorems use kernel reduction of the actual Boolean checks.
The two small extended Euclidean calculations are unfolded first because
the library's well-founded recursion is opaque to ordinary reduction.
-/
namespace PalletLoading.ChainRuns.Examples

private theorem sides23 : sides 2 3 = ⟨2,3,-1,1⟩ := by
  unfold sides Nat.xgcd
  rw [Nat.xgcdAux, Nat.xgcdAux, Nat.xgcdAux]
  rfl

private theorem sides25 : sides 2 5 = ⟨2,5,-2,1⟩ := by
  unfold sides Nat.xgcd
  rw [Nat.xgcdAux, Nat.xgcdAux, Nat.xgcdAux]
  rfl

private theorem sides35 : sides 3 5 = ⟨3,5,2,-1⟩ := by
  unfold sides Nat.xgcd
  rw [Nat.xgcdAux, Nat.xgcdAux, Nat.xgcdAux, Nat.xgcdAux]
  rfl

/-- The repeated move of the two six-step examples is one record here. -/
def six (W H : ℕ) : List Node :=
  [⟨W,H,[⟨(3,-5),1,none⟩,⟨(-2,3),2,none⟩,⟨(4,-2),1,none⟩,
    ⟨(-7,2),1,none⟩,⟨(2,1),1,none⟩],false⟩]

theorem six_steps :
    verify 89 91 3 5 504 (six 89 91) = true ∧
    verify 104 121 3 5 803 (six 104 121) = true := by
  simp only [verify, accept, read]
  erw [sides35]
  decide

/-- Eight tiles at the root and three in a child with the opposite side order. -/
def dual : List Node :=
  [⟨2,16,[⟨(1,1),1,none⟩,⟨(0,1),1,none⟩],false⟩,
   ⟨7,16,[⟨(1,0),1,none⟩,⟨(0,8),1,some 0⟩],true⟩]

theorem two_levels :
    verify 7 16 2 5 11 dual (some 2) = true ∧
    verify 7 16 2 5 11 dual (some 1) = false ∧
    verify 7 16 2 5 12 dual = false := by
  simp only [verify, accept, read]
  erw [sides25]
  decide

/-- A common divisor of three, both pallet remainders and reversed input sides. -/
theorem raw_input : RealPacks 23 49 15 6 11 := by
  apply verify_sound (program := dual) (limit := some 2)
  simp only [verify, accept, read]
  erw [sides25]
  decide

/-- The first and last runs reuse child zero. An occurrence of the very same
move leaves its gap empty. The negative horizontal move uses child one. -/
def mixed (m : ℕ) : List Node :=
  [⟨2,3,[],true⟩, ⟨4,3,[],true⟩,
   ⟨4*m+10,6*m+12,[⟨(1,-1),m,some 0⟩,⟨(-2,1),m,some 1⟩,⟨(1,-1),1,none⟩,
     ⟨(1,-1),1,some 0⟩],false⟩]

/-- 2 raised to the power 4096. -/
def big : ℕ := 1 <<< 4096

theorem mixed_count :
    verify (4*big+10) (6*big+12) 2 3 (4*big*big+18*big+19) (mixed big) (some 2) = true ∧
    verify (4*big+10) (6*big+12) 2 3 (4*big*big+18*big+20) (mixed big) = false := by
  simp only [verify, accept, read]
  erw [sides23]
  decide

theorem mixed_pack : RealPacks (4*big+10) (6*big+12) 2 3 (4*big*big+18*big+19) :=
  verify_sound mixed_count.1

/-- A nonzero loss of five per occurrence, with a large surplus on the first wall. -/
theorem empty_gaps :
    let W := 3+4*big+6*(1 <<< 1024)
    let H := 8+3*big
    RealPacks W H 2 3 ((W*H-5*big)/6) := by
  intro W H
  apply verify_sound (program := [⟨W,H,[⟨(2,-1),big,none⟩],false⟩]) (limit := none)
  simp only [verify, accept, read]
  erw [sides23]
  decide +revert

/-- Invalid references, a mismatched child of equal area, an empty program,
a zero target and zero multiplicity all fail. The valid empty-gap version packs eleven. -/
theorem checks :
    verify 8 9 2 3 11 [⟨8,9,[⟨(1,-1),1,none⟩],false⟩] = true ∧
    verify 8 9 2 3 11 [⟨8,9,[⟨(1,-1),1,some 0⟩],false⟩] = false ∧
    verify 8 9 2 3 11 [⟨3,2,[],false⟩, ⟨8,9,[⟨(1,-1),1,some 0⟩],false⟩] = false ∧
    verify 8 9 2 3 11 [] = false ∧
    verify 8 9 2 3 0 [⟨8,9,[⟨(1,-1),1,none⟩],false⟩] = false ∧
    verify 6 6 2 3 6 [⟨6,6,[⟨(0,0),0,none⟩],false⟩] = false := by
  simp only [verify, accept, read]
  erw [sides23]
  decide

/-- Every new node uses two copies of the preceding subtree. -/
def tower : ℕ → List Node
  | 0 => [⟨2,6,[],true⟩]
  | i+1 => tower i ++ [⟨4*(1 <<< i),6,[⟨(↑(1 <<< i : ℕ),-2),2,some i⟩],false⟩]

theorem tower_check :
    verify 32 6 2 3 32 (tower 4) (some 5) = true ∧
    verify 32 6 2 3 32 (tower 4) (some 4) = false := by
  simp only [verify, accept, read]
  erw [sides23]
  decide

-- Runtime checks of the same arithmetic and of a deeply shared subtree.
#eval read 7 16 2 5 dual
#eval verify (4*big+10) (6*big+12) 2 3 (4*big*big+18*big+19) (mixed big)
#eval read (2 <<< 256) 6 2 3 (tower 256)

#print axioms six_steps
#print axioms two_levels
#print axioms raw_input
#print axioms mixed_count
#print axioms mixed_pack
#print axioms empty_gaps
#print axioms checks
#print axioms tower_check

end PalletLoading.ChainRuns.Examples
