import AffineRank

/-!
Bit-sliced arithmetic.  A natural number represents a simultaneous Boolean
value on 65,536 inputs. Each lemma below is pointwise. In particular, none
of the data used later is trusted to encode any mathematical claim.
-/
namespace BitColumns
open AffineRank

def mask (n : Nat) := (1 <<< n) - 1

@[simp] theorem mask_bit (n i : Nat) : (mask n).testBit i = decide (i < n) := by
  simp [mask,Nat.shiftLeft_eq]

def cat (n lo hi : Nat) := (lo &&& mask n) ||| (hi <<< n)

@[simp] theorem cat_low (n lo hi i : Nat) (h : i<n) :
    (cat n lo hi).testBit i = lo.testBit i := by
  simp [cat,h,show ¬i≥n by omega]

@[simp] theorem cat_high (n lo hi i : Nat) : (cat n lo hi).testBit (n+i) = hi.testBit i := by
  simp [cat,show ¬n+i<n by omega]

/-- The jth input bit over all inputs of width n. -/
def column : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,j =>
    if n = j then cat (2^n) 0 (mask (2^n))
    else let c := column n j; cat (2^n) c c

theorem column_bit (n j i : Nat) (hi : i < 2^n) (hj : j < n) :
    (column n j).testBit i = i.testBit j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    rw [column]
    by_cases h : i < 2^n
    · by_cases h' : n = j
      · subst j
        rw [if_pos rfl,cat_low _ _ _ _ h, Nat.testBit_lt_two_pow h]
        simp
      · rw [if_neg h',cat_low _ _ _ _ h]
        exact ih i h (by omega)
    · let k := i - 2^n
      have hk : k < 2^n := by unfold k; omega
      rw [show i = 2^n + k by unfold k; omega]
      by_cases h' : n = j
      · subst j
        rw [if_pos rfl,cat_high,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hk]
        simp [hk]
      · have hj' : j < n := by omega
        rw [if_neg h',cat_high,Nat.testBit_two_pow_add_gt hj' k]
        exact ih k hk hj'

def repeatRows (v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => let c := repeatRows v n; cat (256 * 2^n) c c

theorem repeatRows_bit (v n a r : Nat) (ha : a < 2^n) (hr : r < 256) :
    (repeatRows v n).testBit (256*a+r) = v.testBit r := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this,repeatRows]
  | succ n ih =>
    rw [Nat.pow_succ] at ha
    rw [repeatRows]
    by_cases h : a < 2^n
    · rw [cat_low _ _ _ _ (by omega)]
      exact ih a h
    · let j := a - 2^n
      have hj : j < 2^n := by unfold j; omega
      rw [show 256*a+r=256*2^n+(256*j+r) by unfold j; omega,cat_high]
      exact ih j hj

def lane (r a : Matrix) : Nat := 256 * a.toNat + r.toNat

theorem bound8 (a : Matrix) : a.toNat < 256 := a.isLt

theorem lane_bound (r a : Matrix) : lane r a < 65536 := by
  unfold lane
  have := bound8 a
  have := bound8 r
  omega

theorem repeat_lane (v : Nat) (r a : Matrix) :
    (repeatRows v 8).testBit (lane r a) = v.testBit r.toNat :=
  repeatRows_bit v 8 _ _ (bound8 a) (bound8 r)

abbrev V := Nat → Nat

def R : V := fun j => if j < 8 then column 16 j else 0
def A : V := fun j => if j < 8 then column 16 (8+j) else 0
def K (m : Matrix) : V := fun j => if m.getLsbD j then mask 65536 else 0
def add (x y : V) : V := fun j => x j ^^^ y j

def Enc (i : Nat) (x : V) (a : Matrix) : Prop :=
  ∀ j, (x j).testBit i = a.getLsbD j

theorem R_enc (r a : Matrix) : Enc (lane r a) R r := by
  intro j
  unfold R
  by_cases hj : j < 8
  · rw [if_pos hj,column_bit _ _ _ (lane_bound r a) (by omega)]
    change (2^8*a.toNat+r.toNat).testBit j = _
    rw [Nat.testBit_two_pow_mul_add _ r.isLt,if_pos hj]
    rfl
  · rw [if_neg hj, BitVec.getLsbD_ge _ _ (Nat.le_of_not_lt hj)]
    simp

theorem A_enc (r a : Matrix) : Enc (lane r a) A a := by
  intro j
  unfold A
  by_cases hj : j < 8
  · rw [if_pos hj,column_bit _ _ _ (lane_bound r a) (by omega)]
    change (2^8*a.toNat+r.toNat).testBit (8+j) = _
    rw [Nat.testBit_two_pow_mul_add _ r.isLt,if_neg (by omega), Nat.add_sub_cancel_left]
    rfl
  · rw [if_neg hj, BitVec.getLsbD_ge _ _ (Nat.le_of_not_lt hj)]
    simp

theorem K_enc (r a m : Matrix) : Enc (lane r a) (K m) m := by
  intro j
  unfold K
  cases h : m.getLsbD j <;> simp [lane_bound]

theorem add_enc {i : Nat} {x y : V} {a b : Matrix} (hx : Enc i x a) (hy : Enc i y b) :
    Enc i (add x y) (a ^^^ b) := by
  intro j
  simp only [add, Nat.testBit_xor, BitVec.getLsbD_xor, hx j, hy j]

def part (s : Matrix) (v : V) (n j : Nat) : Nat :=
  if (mm s (BitVec.ofNat 8 (2^n))).getLsbD j then v n else 0

def left (s : Matrix) (v : V) : V := fun j =>
  part s v 0 j ^^^ part s v 1 j ^^^ part s v 2 j ^^^ part s v 3 j ^^^
  part s v 4 j ^^^ part s v 5 j ^^^ part s v 6 j ^^^ part s v 7 j

def component (a : Matrix) (j : Nat) : Matrix :=
  if a.getLsbD j then BitVec.ofNat 8 (2^j) else 0

set_option maxHeartbeats 4000000 in
private theorem decompose : ∀ a : Matrix,
    component a 0 ^^^ component a 1 ^^^ component a 2 ^^^ component a 3 ^^^
    component a 4 ^^^ component a 5 ^^^ component a 6 ^^^ component a 7 = a := by decide +kernel

theorem left_enc {i : Nat} {v : V} {a : Matrix} (s : Matrix) (h : Enc i v a) :
    Enc i (left s v) (mm s a) := by
  intro j
  have hp (k : Nat) : (part s v k j).testBit i = (mm s (component a k)).getLsbD j := by
    unfold part component
    split <;> rename_i e <;> split <;> rename_i d <;>
      simp [h k,d,mm_zero,e,show mm s 0#8 = 0#8 from mm_zero s]
  unfold left
  simp only [Nat.testBit_xor,hp,← BitVec.getLsbD_xor,← mm_xor,decompose]

/-- Sparse binary polynomials of degree at most four. Repeated indices in
a monomial permit degree one, two and three. -/
abbrev Term := Nat × Nat × Nat × Nat
abbrev Poly := List Term

def eval (xs : Poly) (v : V) : Nat :=
  xs.foldr (fun p a => (v p.1 &&& v p.2.1 &&& v p.2.2.1 &&& v p.2.2.2) ^^^ a) 0

def point (xs : Poly) (a : Matrix) : Bool :=
  xs.foldr (fun p b => Bool.xor (a.getLsbD p.1 && a.getLsbD p.2.1 &&
    a.getLsbD p.2.2.1 && a.getLsbD p.2.2.2) b) false

theorem eval_bit {i : Nat} {v : V} {a : Matrix} (h : Enc i v a) (xs : Poly) :
    (eval xs v).testBit i = point xs a := by
  induction xs with
  | nil => simp [eval,point]
  | cons x xs ih =>
    change (_ ^^^ eval xs v).testBit i = Bool.xor _ (point xs a)
    rw [Nat.testBit_xor, ih]
    simp only [Nat.testBit_and,h x.1,h x.2.1,h x.2.2.1,h x.2.2.2]

/-- Quadratic expression in the current position with one binary mask
per coefficient, indexed by the translation part of the tested image. -/
abbrev Pot := Nat × List (Nat × Nat × Nat)

def peval (p : Pot) (v : V) : Nat :=
  p.2.foldr (fun term b =>
    (repeatRows term.2.2 8 &&& v term.1 &&& v term.2.1) ^^^ b) (repeatRows p.1 8)

def ppoint (p : Pot) (r a : Matrix) : Bool :=
  p.2.foldr (fun term b => Bool.xor (term.2.2.testBit r.toNat &&
    a.getLsbD term.1 && a.getLsbD term.2.1) b) (p.1.testBit r.toNat)

theorem peval_bit {v : V} {r a z : Matrix} (h : Enc (lane r a) v z) (p : Pot) :
    (peval p v).testBit (lane r a) = ppoint p r z := by
  rcases p with ⟨c,xs⟩
  induction xs with
  | nil => exact repeat_lane c r a
  | cons x xs ih =>
    change (_ ^^^ peval (c,xs) v).testBit (lane r a) = Bool.xor _ (ppoint (c,xs) r z)
    rw [Nat.testBit_xor,ih]
    simp only [Nat.testBit_and,repeat_lane,h x.1,h x.2.1]

end BitColumns
