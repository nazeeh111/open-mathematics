import MaskVerifier
import PathLifts

/-!
The meaning of the packed checks. The verification statement on masks
implies exactly the two equalities used for all paths in the extension.
No computation is invoked as an additional hypothesis in the final result.
-/

namespace BitColumns
open AffineRank AffineVoltage PlaneReduction

def bit2 (x : Bool) : ZMod 2 := if x then 1 else 0
def bit4 (x : Bool) : ZMod 4 := if x then 2 else 0
def digit (x y : Bool) : ZMod 4 := (if x then 1 else 0) + bit4 y

def read (x : Word) (i : Nat) := digit (x.1.testBit i) (x.2.testBit i)

def scalar (d : Data) : Scalar := fun g j =>
  let z := d.atEdge (sl g) j.val
  digit (point z.low (tr g)) (point z.high (tr g))

def coeff (d : Data) : Coeff := fun t h j =>
  bit2 (point (d.atEdge h j.val).pair t)

def potential (d : Data) (q g : Q) : ZMod 4 :=
  bit4 (ppoint (d.atVertex (sl q) (sl g)) (tr q) (tr g))

private theorem plus_point : ∀ a b c d : Bool,
    digit (a ^^ c) (b ^^ d ^^ (a && c)) = digit a b + digit c d := by decide

private theorem adjust_point : ∀ a b c d : Bool,
    digit a (b ^^ c ^^ d) = digit a b + pairCost (bit2 c + bit2 d) := by decide

theorem read_plus (x y : Word) (i : Nat) : read (plus x y) i = read x i + read y i := by
  simp only [read,plus,Nat.testBit_xor,Nat.testBit_and]
  exact plus_point _ _ _ _

theorem read_write {a : V} {x : Matrix} {i : Nat} (h : Enc i a x) (e : Entry) :
    read (write e a) i = digit (point e.low x) (point e.high x) := by
  simp only [read,write,eval_bit h]

private theorem write_scalar {d : Data} {h : Matrix} {j : Fin 3} {m : V} {g : Q} {i : Nat}
    (hg : sl g = h) (hm : Enc i m (tr g)) :
    read (write (d.atEdge h j.val) m) i = scalar d g j := by
  rw [read_write hm, ←hg]
  rfl

theorem poly_zero (xs : Poly) : point xs 0 = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Bool.xor _ (point xs 0) = false
    rw [ih]
    simp

theorem coeff_diag (d : Data) (t g : Q) (j : Fin 3) :
    bit2 (point (d.atEdge (sl g) j.val).pair (tr t)) = diag (coeff d) t (g,j) := by
  unfold diag
  by_cases hz : tr t = 0
  · rw [if_pos hz,hz,poly_zero]; rfl
  · rw [if_neg hz]; rfl

theorem norm_cost (d : Data) (q g : Q) (j : Fin 3) (hq : admissible q) :
    read (norm d (sl q) (sl g) j.val) (lane (tr q) (tr g)) =
      cost (scalar d) (coeff d) q g j := by
  let i := lane (tr q) (tr g)
  let y := add R (left (sl q) A)
  let t := add R (left (sl q) R)
  let e := d.atEdge (sl g) j.val
  let f := d.atEdge (mm (sl q) (sl g)) j.val
  let z := plus (plus (write e A) (write f y)) (plus (write e (add A t)) (write f (add y t)))
  have hr : Enc i R (tr q) := R_enc _ _
  have ha : Enc i A (tr g) := A_enc _ _
  have hy : Enc i y (tr (q*g)) := add_enc hr (left_enc _ ha)
  have ht : Enc i t (tr (q^2)) := by
    rw [pow_two]
    exact add_enc hr (left_enc _ hr)
  have hl := sl_pow_four q hq.1
  have hA : Enc i (add A t) (tr (q^2*g)) := by
    rw [tr_mul,hl,one_mm,BitVec.xor_comm]
    exact add_enc ha ht
  have hY : Enc i (add y t) (tr (q^2*(q*g))) := by
    rw [tr_mul,hl,one_mm,BitVec.xor_comm]
    exact add_enc hy ht
  have h₂ (k : Q) : sl (q^2*k) = sl k := by rw [sl_mul,hl,one_mm]
  have rz : read z i = linearCost (scalar d) q g j := by
    unfold z e f linearCost
    rw [read_plus,read_plus,read_plus,write_scalar (j:=j) rfl ha,
      write_scalar (j:=j) (sl_mul q g) hy,write_scalar (j:=j) (h₂ _) hA,
      write_scalar (j:=j) ((h₂ _).trans (sl_mul q g)) hY]
  change digit (z.1.testBit i)
    ((z.2 ^^^ eval e.pair t ^^^ eval f.pair t).testBit i) = _
  rw [Nat.testBit_xor,Nat.testBit_xor,eval_bit ht,eval_bit ht,adjust_point]
  change read z i + pairCost (bit2 (point (d.atEdge (sl g) j.val).pair (tr (q^2))) +
    bit2 (point (d.atEdge (sl (q*g)) j.val).pair (tr (q^2)))) = _
  rw [rz,coeff_diag,coeff_diag]
  rfl

theorem valid_lane (q g : Q) (hq : admissible q) :
    (allowed (sl q)).testBit (lane (tr q) (tr g)) = true := by
  unfold allowed
  split
  · rename_i he
    rw [repeat_lane]
    exact (singular_table _).mpr (by by_contra hm; exact hq.2 ⟨he,hm⟩)
  · rw [mask_bit]
    exact decide_eq_true (lane_bound _ _)

private theorem readRow (d : Data) (h : verifies d = true) (q g : Q) (hq : admissible q)
    (hs : sl q ∈ testParts) :
    (invariant d (sl q) (sl g)).testBit (lane (tr q) (tr g)) = false ∧
    ∀ j : Fin 3, (checks d (sl q) (sl g) j.val).testBit (lane (tr q) (tr g)) = false := by
  have h' : verifyAt d (sl q) = true := List.all_eq_true.mp h _ hs
  have h'' : verify d (sl q) (sl g) = true :=
    List.all_eq_true.mp h' _ (linear_complete _ (det_sl g))
  unfold verify at h''
  have he := congrArg (fun n : Nat => n.testBit (lane (tr q) (tr g))) (eq_of_beq h'')
  simp only [Nat.testBit_and,Nat.testBit_or,valid_lane _ _ hq,Bool.and_true,Nat.zero_testBit,
    Bool.or_eq_false_iff] at he
  obtain ⟨⟨⟨ho,h0⟩,h1⟩,h2⟩ := he
  refine ⟨ho,fun j => ?_⟩
  have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases this with hj|hj|hj
  · rw [hj]; exact h0
  · rw [hj]; exact h1
  · rw [hj]; exact h2

theorem letter_sl (g : Q) (j : Fin 3) : sl (g * letter j) = stepH (sl g) j.val := by
  unfold letter stepH
  split
  · exact mm_one _
  · split <;> rfl

theorem letter_tr (g : Q) (j : Fin 3) (r : Matrix) :
    Enc (lane r (tr g)) (stepA (sl g) j.val) (tr (g * letter j)) := by
  by_cases hj : j.val = 0
  · simp only [stepA,hj,if_true,letter,tr_mul]
    change Enc _ _ (tr g ^^^ mm (sl g) oneMat)
    rw [mm_one]
    exact add_enc (A_enc _ _) (K_enc _ _ _)
  · simp only [stepA,hj,if_false,letter,tr_mul]
    split <;> change Enc _ _ (tr g ^^^ mm (sl g) 0) <;>
      rw [mm_zero] <;> simpa using A_enc r (tr g)

private theorem digit_grad : ∀ a b v w : Bool,
    (a || (b ^^ v ^^ w)) = false → digit a b = bit4 w - bit4 v := by decide

private theorem equal_bits : ∀ u v : Bool, (u ^^ v) = false → bit4 v = bit4 u := by decide

theorem valid_at (d : Data) (h : verifies d = true)
    (q : Q) (hq : admissible q) (hs : sl q ∈ testParts) (g : Q) :
    (∀ j, cost (scalar d) (coeff d) q g j =
      potential d q (g * letter j) - potential d q g) ∧
    potential d q (q * g) = potential d q g := by
  constructor
  · intro j
    have he := (readRow d h q g hq hs).2 j
    rw [← norm_cost d q g j hq]
    unfold checks at he
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,peval_bit (A_enc _ _),
      peval_bit (letter_tr g j _),←letter_sl] at he
    exact digit_grad _ _ _ _ he
  · have he := (readRow d h q g hq hs).1
    have hy := add_enc (R_enc (tr q) (tr g)) (left_enc (sl q) (A_enc (tr q) (tr g)))
    unfold invariant at he
    rw [Nat.testBit_xor,peval_bit (A_enc _ _),peval_bit hy] at he
    exact equal_bits _ _ he

#print axioms valid_at
end BitColumns
