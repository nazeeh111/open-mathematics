import Std

/-! The binary coefficient obstruction for the `F₁₆` shear-lift control. -/

namespace CharacterTables.ShearLift

/-- The polynomial basis of `F₂[t]/(t⁴ + t + 1)`, with low bit first. -/
def basis (i : Fin 4) : BitVec 4 :=
  1 <<< i.val

/-- Multiplication by `t` in the polynomial basis, reducing `t⁴` to `t + 1`. -/
def timesT (a : BitVec 4) : BitVec 4 :=
  (a <<< 1) ^^^ (if a.getLsbD 3 then 3 else 0)

/-- Field multiplication by shift and reduction. -/
def multiply (a b : BitVec 4) : BitVec 4 :=
  (if b.getLsbD 0 then a else 0) ^^^
  (if b.getLsbD 1 then timesT a else 0) ^^^
  (if b.getLsbD 2 then timesT (timesT a) else 0) ^^^
  (if b.getLsbD 3 then timesT (timesT (timesT a)) else 0)

def square (a : BitVec 4) : BitVec 4 := multiply a a

def eighthPower (a : BitVec 4) : BitVec 4 := square (square (square a))

def beta (x y : BitVec 4) : BitVec 4 :=
  multiply x (square y) ^^^ multiply (square x) y

/-- The `γ` coefficients follow the four `δ` coefficients in row-major order. -/
def gammaRow (w y : BitVec 4) : BitVec 20 :=
  ([0, 1, 2, 3] : List Nat).foldl (fun row i =>
    ([0, 1, 2, 3] : List Nat).foldl (fun row j =>
      if w.getLsbD i && y.getLsbD j then row ||| (1 <<< (4 + 4 * i + j)) else row)
      row) 0

def shearRow (a x y : BitVec 4) : BitVec 20 :=
  (multiply a (beta x y)).setWidth 20 ^^^
    gammaRow (multiply a (eighthPower x)) y ^^^
    gammaRow (multiply a (eighthPower y)) x

def hallWittRow (x y z : BitVec 4) : BitVec 20 :=
  gammaRow (beta x y) z ^^^ gammaRow (beta y z) x ^^^ gammaRow (beta z x) y

def parity (bits : BitVec 20) : Nat → Bool
  | 0 => false
  | n + 1 => parity bits n ^^ bits.getLsbD n

/-- The dot product over `F₂`, taking the parity of the bitwise intersection. -/
def evaluatesToZero (coefficients row : BitVec 20) : Prop :=
  parity (coefficients &&& row) 20 = false

private theorem parity_xor (a b : BitVec 20) (n : Nat) :
    parity (a ^^^ b) n = (parity a n ^^ parity b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ih, BitVec.getLsbD_xor]
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_left_comm (parity b n)]

private theorem and_xor (a b c : BitVec 20) :
    a &&& (b ^^^ c) = ((a &&& b) ^^^ (a &&& c)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]

private theorem evaluates_xor {coefficients a b : BitVec 20}
    (ha : evaluatesToZero coefficients a) (hb : evaluatesToZero coefficients b) :
    evaluatesToZero coefficients (a ^^^ b) := by
  unfold evaluatesToZero at *
  rw [and_xor, parity_xor, ha, hb]
  rfl

private theorem parity_unit (a : BitVec 20) (i n : Nat) (hi : i < 20) :
    parity (a &&& BitVec.twoPow 20 i) n =
      (decide (i < n) && a.getLsbD i) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    simp only [parity, ih, BitVec.getLsbD_and, BitVec.getLsbD_twoPow, hi,
      decide_true, Bool.true_and]
    by_cases heq : i = n
    · subst i
      simp
    · have hlt : i < n + 1 ↔ i < n := by omega
      simp [heq, hlt]

private def replay (rows : List (BitVec 20)) : List (BitVec 20 × BitVec 20) →
    List (BitVec 20)
  | [] => rows
  | (a, b) :: steps =>
    if a ∈ rows ∧ b ∈ rows then replay ((a ^^^ b) :: rows) steps else replay rows steps

private theorem replay_valid (coefficients : BitVec 20)
    (steps : List (BitVec 20 × BitVec 20)) (rows : List (BitVec 20))
    (valid : ∀ row ∈ rows, evaluatesToZero coefficients row) :
    ∀ row ∈ replay rows steps, evaluatesToZero coefficients row := by
  induction steps generalizing rows with
  | nil => exact valid
  | cons step steps ih =>
    obtain ⟨a, b⟩ := step
    unfold replay
    split
    · rename_i present
      apply ih
      intro row belongs
      rcases List.mem_cons.mp belongs with rfl | old
      · exact evaluates_xor (valid a present.1) (valid b present.2)
      · exact valid row old
    · exact ih rows valid

private def basisTriples : List (Fin 4 × Fin 4 × Fin 4) :=
  let indices : List (Fin 4) := [0, 1, 2, 3]
  indices.flatMap fun a => indices.flatMap fun b => indices.map fun c => (a, b, c)

private def shearRows : List (BitVec 20) :=
  basisTriples.map fun (a, x, y) => shearRow (basis a) (basis x) (basis y)

private def hallWittRows : List (BitVec 20) :=
  basisTriples.map fun (x, y, z) => hallWittRow (basis x) (basis y) (basis z)

/-- Pairs of row masks whose XORs perform binary Gaussian elimination.
Replay introduces a row only if both inputs have already been justified. -/
private def elimination : List (BitVec 20 × BitVec 20) := [
  (0x1030c, 0x10184),
  (0x0140e, 0x01036),
  (0x01918, 0x01036),
  (0x4240a, 0x40c0e),
  (0x1400f, 0x10184),
  (0x0418b, 0x04245),
  (0x003ce, 0x00288),
  (0x00146, 0x00147),
  (0x19103, 0x10184),
  (0x09087, 0x0c44f),
  (0x054c8, 0x04245),
  (0x0168d, 0x01036),
  (0x006bb, 0x00438),
  (0x00283, 0x00288),
  (0x24447, 0x2828d),
  (0x0c6ca, 0x0c44f),
  (0x00285, 0x00288),
  (0x0000d, 0x0000b),
  (0x2aa81, 0x2828d),
  (0x0280c, 0x02804),
  (0xc440d, 0x82a29),
  (0x46e24, 0x40c0e),
  (0x0622a, 0x04245),
  (0x0206f, 0x02804),
  (0x0086b, 0x0092e),
  (0x00145, 0x00147),
  (0x31105, 0x2828d),
  (0x19388, 0x10184),
  (0x0920c, 0x0c44f),
  (0x05643, 0x04245),
  (0x01406, 0x01036),
  (0x07630, 0x04245),
  (0x03475, 0x02804),
  (0x01c71, 0x01036),
  (0x00c47, 0x0092e),
  (0x00569, 0x00438),
  (0x00151, 0x00147),
  (0x1b810, 0x10184),
  (0x0b994, 0x0c44f),
  (0x07ddb, 0x04245),
  (0x03f9e, 0x02804),
  (0x0179a, 0x01036),
  (0x007ac, 0x00438),
  (0x00394, 0x00288),
  (0x0011c, 0x00147),
  (0x1d980, 0x10184),
  (0x0d804, 0x0c44f),
  (0x01c4b, 0x01036),
  (0x00c7d, 0x0092e),
  (0x00553, 0x00438),
  (0x0016b, 0x00147),
  (0x6e2c0, 0x40c0e),
  (0x2eece, 0x2828d),
  (0x06c43, 0x04245),
  (0x02e06, 0x02804),
  (0x00602, 0x00438),
  (0x0023a, 0x00288),
  (0x00006, 0x00002),
  (0x00016, 0x00002),
  (0x00014, 0x00004),
  (0x0002c, 0x00004),
  (0x00028, 0x00008),
  (0x0005b, 0x00001),
  (0x0005a, 0x00002),
  (0x00058, 0x00008),
  (0x00050, 0x00010),
  (0x000b2, 0x00002),
  (0x000b0, 0x00010),
  (0x000a0, 0x00020),
  (0x00146, 0x00002),
  (0x00144, 0x00004),
  (0x00140, 0x00040),
  (0x00288, 0x00008),
  (0x00280, 0x00080),
  (0x00430, 0x00010),
  (0x00420, 0x00020),
  (0x0092e, 0x00002),
  (0x0092c, 0x00004),
  (0x00928, 0x00008),
  (0x00920, 0x00020),
  (0x00900, 0x00100),
  (0x01036, 0x00002),
  (0x01034, 0x00004),
  (0x01030, 0x00010),
  (0x01020, 0x00020),
  (0x02804, 0x00004),
  (0x02800, 0x00800),
  (0x04245, 0x00001),
  (0x04244, 0x00004),
  (0x04240, 0x00040),
  (0x04200, 0x00200),
  (0x0c44f, 0x00001),
  (0x0c44e, 0x00002),
  (0x0c44c, 0x00004),
  (0x0c448, 0x00008),
  (0x0c440, 0x00040),
  (0x0c400, 0x00400),
  (0x0c000, 0x04000),
  (0x10184, 0x00004),
  (0x10180, 0x00080),
  (0x10100, 0x00100),
  (0x2828d, 0x00001),
  (0x2828c, 0x00004),
  (0x28288, 0x00008),
  (0x28280, 0x00080),
  (0x28200, 0x00200),
  (0x28000, 0x08000),
  (0x40c0e, 0x00002),
  (0x40c0c, 0x00004),
  (0x40c08, 0x00008),
  (0x40c00, 0x00400),
  (0x40800, 0x00800),
  (0x82a29, 0x00001),
  (0x82a28, 0x00008),
  (0x82a20, 0x00020),
  (0x82a00, 0x00200),
  (0x82800, 0x00800),
  (0x82000, 0x02000),
]

private theorem units_in_replay :
    ∀ i : Fin 20, BitVec.twoPow 20 i.val ∈ replay (shearRows ++ hallWittRows) elimination := by
  decide +kernel

/-- The shear and Hall–Witt equations on basis triples force all twenty binary
coefficients to vanish. -/
theorem coefficients_eq_zero (coefficients : BitVec 20)
    (shear : ∀ a x y : Fin 4,
      evaluatesToZero coefficients (shearRow (basis a) (basis x) (basis y)))
    (hallWitt : ∀ x y z : Fin 4,
      evaluatesToZero coefficients (hallWittRow (basis x) (basis y) (basis z))) :
    coefficients = 0 := by
  have valid : ∀ row ∈ shearRows ++ hallWittRows, evaluatesToZero coefficients row := by
    intro row member
    rcases List.mem_append.mp member with memShear | memHallWitt
    · obtain ⟨⟨a, x, y⟩, _, rfl⟩ := List.mem_map.mp memShear
      exact shear a x y
    · obtain ⟨⟨x, y, z⟩, _, rfl⟩ := List.mem_map.mp memHallWitt
      exact hallWitt x y z
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have unit := replay_valid coefficients elimination _ valid _ (units_in_replay ⟨i, hi⟩)
  unfold evaluatesToZero at unit
  simpa [parity_unit coefficients i 20 hi, hi] using unit

#print axioms coefficients_eq_zero

end CharacterTables.ShearLift
