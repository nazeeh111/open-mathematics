import Std

set_option autoImplicit false

namespace DegreeFourSlopes.TreePalette

abbrev Numerators := Int × Int

/-- An exact rational vector represented with a shared denominator. -/
structure FractionVector where
  numerator : Numerators
  denominator : Int
  deriving DecidableEq

def depthBase (D : Nat) : Int := 8 * ((D : Int) + 1)
def slotBase (W : Nat) : Int := 16 * ((W : Int) + 1)

def denominator (D W depth : Nat) : Int :=
  depthBase D ^ depth * (slotBase W * slotBase W)

def centerStep (D W : Nat) (center : Numerators) (child : Int) : Numerators :=
  let q := depthBase D
  let m := slotBase W
  (q * center.1 + q * (m * m), q * center.2 + q * (child * (m * m)))

/-- At depth h the denominator is q^h m². Appending a child index i adds
q^(−h) times (1,i) to the center. -/
def centerNumerators (D W : Nat) (word : List Int) : Numerators :=
  word.foldl (centerStep D W) (0, 0)

theorem center_append (D W : Nat) (word : List Int) (i : Int) :
    centerNumerators D W (word ++ [i]) = centerStep D W (centerNumerators D W word) i := by
  simp [centerNumerators, List.foldl_append]

def slotNumerators (W : Nat) (center : Numerators) (j : Int) : Numerators :=
  (center.1 + slotBase W * j, center.2 - j * j)

def point (D W : Nat) (word : List Int) (j : Int) : FractionVector :=
  ⟨slotNumerators W (centerNumerators D W word) j, denominator D W word.length⟩

def subtract (d : Int) (a b : Numerators) : FractionVector :=
  ⟨(b.1 - a.1, b.2 - a.2), d⟩

def scale (q : Int) (p : Numerators) : Numerators := (q * p.1, q * p.2)

theorem denominator_pos (D W depth : Nat) : 0 < denominator D W depth := by
  have hq : 0 < depthBase D := by
    unfold depthBase
    omega
  have hm : 0 < slotBase W := by
    unfold slotBase
    omega
  exact Int.mul_pos (Int.pow_pos hq) (Int.mul_pos hm hm)

theorem denominator_succ (D W depth : Nat) :
    denominator D W (depth + 1) = depthBase D * denominator D W depth := by
  simp only [denominator, Int.pow_succ]
  ac_rfl

def intrabag (D W : Nat) (word : List Int) (j k : Int) : FractionVector :=
  subtract (point D W word j).denominator
    (point D W word j).numerator (point D W word k).numerator

def interbag (D W : Nat) (word : List Int) (i j k : Int) : FractionVector :=
  let child := point D W (word ++ [i]) k
  subtract child.denominator (scale (depthBase D) (point D W word j).numerator) child.numerator

/-- The intrabag direction is represented by (m, −(j+k)). -/
theorem intrabag_factor (D W : Nat) (word : List Int) (j k : Int) :
    intrabag D W word j k =
      ⟨scale (k - j) (slotBase W, -(j + k)), denominator D W word.length⟩ := by
  simp only [intrabag, point, slotNumerators, subtract, scale, FractionVector.mk.injEq,
    Prod.mk.injEq, true_and, and_true]
  constructor
  · rw [Int.sub_mul, Int.mul_comm k (slotBase W), Int.mul_comm j (slotBase W)]
    omega
  · simp only [Int.mul_neg, Int.sub_mul, Int.mul_add, Int.mul_comm j k]
    omega

def interbagTemplate (D W : Nat) (i j k : Int) : Numerators :=
  let q := depthBase D
  let m := slotBase W
  (q * (m * m) + m * k - q * (m * j), q * (i * (m * m)) - k * k + q * (j * j))

/-- The common denominator cancels when taking a direction. The numerator
depends only on the child index and the two slot indices. -/
theorem interbag_factor (D W : Nat) (word : List Int) (i j k : Int) :
    interbag D W word i j k =
      ⟨interbagTemplate D W i j k, denominator D W (word.length + 1)⟩ := by
  simp only [interbag, point, center_append, centerStep, slotNumerators, subtract, scale,
    interbagTemplate, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    FractionVector.mk.injEq, Prod.mk.injEq, true_and, and_true]
  constructor <;> simp only [Int.mul_add, Int.mul_sub] <;> omega

/-- Every child slot is strictly to the right of every parent slot after
rescaling to the common positive denominator. -/
theorem interbag_right (D W : Nat) (i j k : Int) (hj : j ≤ (W : Int)) (hk : 0 ≤ k) :
    0 < (interbagTemplate D W i j k).1 := by
  have hq : 0 < depthBase D := by
    unfold depthBase
    omega
  have hm : 0 < slotBase W := by
    unfold slotBase
    omega
  have hjm : 0 < slotBase W - j := by
    unfold slotBase
    omega
  have h := Int.mul_pos hq (Int.mul_pos hm hjm)
  have hk' := Int.mul_nonneg (Int.le_of_lt hm) hk
  simp only [Int.mul_sub] at h
  change 0 < depthBase D * (slotBase W * slotBase W) + slotBase W * k -
    depthBase D * (slotBase W * j)
  omega

/-- Every child slot is strictly higher than every parent slot. -/
theorem interbag_above (D W : Nat) (i j k : Int)
    (hi : 1 ≤ i) (hk0 : 0 ≤ k) (hk : k ≤ (W : Int)) :
    0 < (interbagTemplate D W i j k).2 := by
  let q := depthBase D
  let m := slotBase W
  have hq : 1 ≤ q := by
    unfold q depthBase
    omega
  have hm : 0 < m := by
    unfold m slotBase
    omega
  have hkm : k < m := by
    unfold m slotBase
    omega
  have hmk : k * k ≤ m * k := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hkm) hk0
  have hmm : m * k < m * m := by
    rw [Int.mul_comm m k]
    exact Int.mul_lt_mul_of_pos_right hkm hm
  have hms : 0 ≤ m * m := Int.mul_nonneg (Int.le_of_lt hm) (Int.le_of_lt hm)
  have hi' := Int.mul_le_mul_of_nonneg_right hi hms
  rw [Int.one_mul] at hi'
  have hi'' : 0 ≤ i * (m * m) := Int.mul_nonneg (by omega) hms
  have hqi := Int.mul_le_mul_of_nonneg_right hq hi''
  rw [Int.one_mul] at hqi
  have hjj : 0 ≤ j * j := by
    by_cases hj : 0 ≤ j
    · exact Int.mul_nonneg hj hj
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hqj : 0 ≤ q * (j * j) := Int.mul_nonneg (by omega) hjj
  change 0 < q * (i * (m * m)) - k * k + q * (j * j)
  omega

private theorem fold_x_of_length (D W : Nat)
    (left right : List Int) (a b : Numerators) (hlen : left.length = right.length)
    (hx : a.1 = b.1) :
    (left.foldl (centerStep D W) a).1 = (right.foldl (centerStep D W) b).1 := by
  induction left generalizing right a b with
  | nil =>
    cases right with
    | nil => exact hx
    | cons x right => simp at hlen
  | cons x left ih =>
    cases right with
    | nil => simp at hlen
    | cons y right =>
      simp only [List.foldl_cons]
      apply ih
      · simpa using hlen
      · simp [centerStep, hx]

theorem center_x_of_length (D W : Nat) (left right : List Int)
    (hlen : left.length = right.length) :
    (centerNumerators D W left).1 = (centerNumerators D W right).1 :=
  fold_x_of_length D W left right (0, 0) (0, 0) hlen rfl

/-- Every slot of the next depth is strictly to the right of every slot of the
preceding depth, regardless of the two host bags. The inequality compares
the rational coordinates by cross multiplication of positive denominators. -/
theorem adjacent_x_layers (D W : Nat) (left right : List Int) (j k : Int)
    (hlen : right.length = left.length + 1) (hj : j ≤ (W : Int)) (hk : 0 ≤ k) :
    (point D W left j).numerator.1 * (point D W right k).denominator <
      (point D W right k).numerator.1 * (point D W left j).denominator := by
  have hnum := interbag_right D W 0 j k hj hk
  have heq := congrArg (fun p : FractionVector => p.numerator.1)
    (interbag_factor D W left 0 j k)
  change (interbag D W left 0 j k).numerator.1 = (interbagTemplate D W 0 j k).1 at heq
  rw [← heq] at hnum
  change 0 < (point D W (left ++ [0]) k).numerator.1 -
    depthBase D * (point D W left j).numerator.1 at hnum
  have hright : (point D W (left ++ [0]) k).numerator.1 =
      (point D W right k).numerator.1 := by
    have hdepth : (left ++ [0]).length = right.length := by simp [hlen]
    simp [point, slotNumerators, center_x_of_length D W _ _ hdepth]
  rw [hright] at hnum
  have hd : (point D W right k).denominator =
      depthBase D * (point D W left j).denominator := by
    simp [point, hlen, denominator_succ]
  rw [hd]
  calc
    _ = (depthBase D * (point D W left j).numerator.1) *
        (point D W left j).denominator := by ac_rfl
    _ < _ := Int.mul_lt_mul_of_pos_right (by omega) (denominator_pos D W left.length)

end DegreeFourSlopes.TreePalette

#print axioms DegreeFourSlopes.TreePalette.intrabag_factor
#print axioms DegreeFourSlopes.TreePalette.interbag_factor
#print axioms DegreeFourSlopes.TreePalette.denominator_pos
#print axioms DegreeFourSlopes.TreePalette.interbag_right
#print axioms DegreeFourSlopes.TreePalette.interbag_above

#print axioms DegreeFourSlopes.TreePalette.adjacent_x_layers
