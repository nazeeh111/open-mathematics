import Std

/-!
Finite binary regular-module checks. Indices 0 through 3 are the rotations
r^i, while indices 4 through 7 are the reflections r^i b. Here b = 4,
c = 5, and the central involution is r^2 = 2. A vector is the bit mask
of the chosen basis elements. These checks do not identify the model
with any abstract marked subgroup.
-/

namespace DihedralOrbit

def multiply (g h : Nat) : Nat :=
  let j := h % 4
  ((g % 4 + (if g < 4 then j else 4 - j)) % 4) + 4 * ((g / 4 + h / 4) % 2)

def basis (g : Nat) : Nat := 1 <<< g

def rightAction (v g : Nat) : Nat :=
  (List.range 8).foldl (fun result i =>
    if v.testBit i then result ^^^ basis (multiply i g) else result) 0

def b : Nat := 4
def c : Nat := 5
def central : Nat := 2
def p : Nat := basis 0 ^^^ basis central

def subgroupNorm (elements : List Nat) : Nat :=
  (elements.map basis).foldl (· ^^^ ·) 0

def w : Nat := subgroupNorm [0, 2, 5, 7]
def z : Nat := subgroupNorm [0, 2, 4, 6]
def allSum : Nat := subgroupNorm (List.range 8)

def canonical (v : Nat) : Nat := min v (v ^^^ allSum)

def baseKernel : List Nat := [0, w, z, w ^^^ z, allSum, allSum ^^^ w,
  allSum ^^^ z, allSum ^^^ w ^^^ z]

def baseCanonical (v : Nat) : Nat :=
  baseKernel.foldl (fun current offset => min current (v ^^^ offset)) v

def normFour (v g : Nat) : Nat :=
  let g2 := multiply g g
  v ^^^ rightAction v g ^^^ rightAction v g2 ^^^ rightAction v (multiply g2 g)

def oddWeight (v : Nat) : Bool :=
  (List.range 8).foldl (fun parity i => parity != v.testBit i) false

def rotationOrderFour (g : Nat) : Bool := g == 1 || g == 3

def expectedNorm (v g : Nat) : Nat :=
  if rotationOrderFour g && oddWeight v then 15 else 0

theorem named_norms :
    allSum = 255 ∧ w = 165 ∧ z = 85 ∧
      canonical (w ^^^ z) = 15 ∧
      canonical (normFour 1 (multiply b c)) = canonical (w ^^^ z) ∧
      p ^^^ rightAction p c = w ∧ p ^^^ rightAction p b = z := by decide

def orbitOfP : List Nat := ((List.range 8).map (fun g => canonical (rightAction p g))).eraseDups

def cosetOfP : List Nat := ([0, w, z, w ^^^ z].map (fun k => canonical (p ^^^ k))).eraseDups

theorem orbit_is_coset :
    orbitOfP.length = 4 ∧ orbitOfP.all (fun v => cosetOfP.contains v) = true ∧
      cosetOfP.all (fun v => orbitOfP.contains v) = true := by decide

theorem dimensions_and_orbit :
    ((List.range 256).map canonical).eraseDups.length = 128 ∧
    ((List.range 256).map baseCanonical).eraseDups.length = 32 ∧
    ((List.range 8).map (fun g => canonical (rightAction 1 g))).eraseDups.length = 8 ∧
    ((List.range 8).map (fun g => baseCanonical (rightAction 1 g))).eraseDups.length = 8 := by
  decide +kernel

def pairMul (x y : Nat × Nat) : Nat × Nat :=
  (rightAction x.1 y.2 ^^^ y.1, multiply x.2 y.2)

def pairSquare (x : Nat × Nat) : Nat × Nat := pairMul x x

def pairFourth (x : Nat × Nat) : Nat × Nat := pairSquare (pairSquare x)

def pairEighth (x : Nat × Nat) : Nat × Nat := pairSquare (pairFourth x)

theorem kernel_invariant :
    baseKernel.length = baseKernel.eraseDups.length ∧
    baseKernel.all (fun k => baseKernel.all (fun j => baseKernel.contains (k ^^^ j))) = true ∧
    (List.range 8).all (fun g =>
      (rightAction allSum g == allSum) &&
        baseKernel.all (fun k => baseKernel.contains (rightAction k g))) = true := by decide

theorem odd_class_count :
    ((List.range 256).filter (fun v => (canonical v == v) && oddWeight v)).length = 64 := by
  decide +kernel

def checkNorm (v g : Nat) : Bool :=
  canonical (normFour v g) == expectedNorm v g &&
    baseCanonical (normFour v g) == 0 &&
    pairFourth (v, g) == (normFour v g, 0) &&
    pairEighth (v, g) == (0, 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem normCertificate :
    (List.range 256).all (fun v => (List.range 8).all (checkNorm v)) = true := by
  decide +kernel

/-- The fourth-power norm in the seven-coordinate quotient is nonzero
exactly on odd-weight vectors and order-four rotations. The further
quotient kills every fourth-power norm. -/
theorem norm_classification {v g : Nat} (hv : v < 256) (hg : g < 8) :
    canonical (normFour v g) = expectedNorm v g ∧ baseCanonical (normFour v g) = 0 ∧
      pairFourth (v, g) = (normFour v g, 0) ∧ pairEighth (v, g) = (0, 0) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp normCertificate v (List.mem_range.mpr hv)) g (List.mem_range.mpr hg)
  simpa [checkNorm, and_assoc] using h

/-- The fourth power in the seven-coordinate quotient, computed from
pair multiplication. The 15 coordinate is the nonzero class of w XOR z. -/
theorem pair_fourth_class {v g : Nat} (hv : v < 256) (hg : g < 8) :
    (canonical (pairFourth (v, g)).1, (pairFourth (v, g)).2) =
      (expectedNorm v g, 0) := by
  obtain ⟨hn, _, hf, _⟩ := norm_classification hv hg
  rw [hf, Prod.fst, Prod.snd, hn]

end DihedralOrbit
