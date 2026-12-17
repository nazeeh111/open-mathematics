import PrintedTable

/-!
All lifts can be checked using four of the sixteen linear parts whose
square is the identity. Conjugate the tested image by a power of the
order-five generator while translating the starting point on the left
by the same power. Both normalized matrix inputs stay unchanged.
-/

namespace Kourovka2049

open AffineVoltage AffineRank PlaneReduction
open BitColumns (scalar coeff testParts squareParts square_complete)
open BitColumns.Printed (printedDigit printedPair scalar_agrees correction_agrees
  square_singular representative code)
open BitColumns.Example (witness)

noncomputable section

/-- Direct use of the twelve rows in the manuscript. -/
def c : Scalar := fun g j =>
  printedDigit (sl g) j (mm (adj (sl g)) (tr g))

/-- Choose zero on invertible translation differences and on the diagonal.
The possible nonzero values are indexed by the 75 singular nonzero matrices. -/
def b : Coeff := fun t h j =>
  if t = 0 then 0 else
  if det t = 0 then printedPair h j (mm (adj h) t) else 0

theorem cost_table (q g : Q) (j : Fin 3) (hq : q^4 = 1) :
    cost c b q g j = cost (scalar witness) (coeff witness) q g j := by
  have sc : c = scalar witness := by
    funext a k
    exact (scalar_agrees a k).symm
  have dc (a : Q) : diag b (q^2) (a,j) = diag (coeff witness) (q^2) (a,j) := by
    rw [correction_agrees q a j hq]
    unfold diag b
    by_cases hz : tr (q^2) = 0 <;> simp only [hz,if_true,if_false,square_singular q hq]
  rw [cost,cost,sc,dc g,dc (q*g)]

private def powerIndex (s : Matrix) : ℕ :=
  if s = 97 ∨ s = 154 ∨ s = 223 then 1 else
  if s = 56 ∨ s = 73 ∨ s = 190 then 2 else
  if s = 69 ∨ s = 81 ∨ s = 247 then 3 else
  if s = 113 ∨ s = 166 ∨ s = 235 then 4 else 0

private def rotation : ℕ → Matrix
  | 0 => oneMat
  | n+1 => mm 47 (rotation n)

def k (q : Q) : Q := (letter 2) ^ powerIndex (sl q)

def rotate (q : Q) : Q := k q * q * (k q)⁻¹

private theorem sl_rotation (n : ℕ) : sl ((letter 2)^n) = rotation n := by
  induction n with
  | zero => rw [pow_zero,sl_one,rotation]
  | succ n ih => rw [pow_succ',sl_mul,ih]; rfl

private theorem xor_nil (a : Matrix) : a ^^^ 0 = a := by simp
private theorem nil_xor (a : Matrix) : 0 ^^^ a = a := by simp

private theorem tr_rotation (n : ℕ) : tr ((letter 2)^n) = 0 := by
  induction n with
  | zero => rw [pow_zero,tr_one]
  | succ n ih => rw [pow_succ',tr_mul,ih,mm_zero,xor_nil]; rfl

theorem tr_k (q : Q) : tr (k q) = 0 := tr_rotation _

set_option maxHeartbeats 2000000 in
private theorem representative_list :
    squareParts.all (fun s =>
      let a := rotation (powerIndex s)
      decide (mm (mm a s) (adj a) ∈ testParts)) = true := by
  decide +kernel

theorem rotate_mem (q : Q) (hq : admissible q) : sl (rotate q) ∈ testParts := by
  have hs := square_complete (sl q) (det_sl q)
    (by simpa only [pow_two,sl_mul] using sl_pow_four q hq.1)
  rw [rotate,sl_mul,sl_mul,sl_inv,k,sl_rotation]
  exact of_decide_eq_true (List.all_eq_true.mp representative_list _ hs)

theorem rotate_admissible (q : Q) (hq : admissible q) : admissible (rotate q) := by
  constructor
  · rw [rotate,conj_pow,hq.1]
    simp
  · intro h
    apply hq.2
    simpa [rotate,mul_assoc] using good_conj _ (k q)⁻¹ h

private theorem rep_step (h : Matrix) : representative (mm 47 h) = representative h := by
  have pow5 : mm (mm (mm (mm 47 47) 47) 47) 47 = oneMat := by decide +kernel
  have cyc : mm 47 (mm 47 (mm 47 (mm 47 (mm 47 h)))) = h := by
    rw [← mm_assoc,← mm_assoc,← mm_assoc,← mm_assoc,pow5,one_mm]
  unfold representative
  dsimp only
  rw [cyc]
  ac_rfl

private theorem rep_rotation (n : ℕ) (h : Matrix) :
    representative (mm (rotation n) h) = representative h := by
  induction n with
  | zero => rw [rotation,one_mm]
  | succ n ih => rw [rotation,mm_assoc,rep_step,ih]

private theorem code_eq (q g : Q) (j : ℕ) : code (sl (k q * g)) j = code (sl g) j := by
  simp only [code,sl_mul,k,sl_rotation,rep_rotation]

private theorem normalized (z g : Q) (a : Matrix) :
    mm (adj (sl (z * g))) (mm (sl z) a) = mm (adj (sl g)) a := by
  rw [←mm_assoc,←sl_inv,←sl_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,sl_inv]

private theorem scalar_inv (q g : Q) (j : Fin 3) : c (k q * g) j = c g j := by
  rw [c,c,tr_mul,tr_k,nil_xor,normalized]
  simp only [printedDigit,code_eq]

private theorem diag_inv (q u g : Q) (j : Fin 3) :
    diag b (k q * u * (k q)⁻¹) (k q * g,j) = diag b u (g,j) := by
  have e : tr (k q * u * (k q)⁻¹) = mm (sl (k q)) (tr u) := by
    rw [tr_mul,tr_inv,tr_k,mm_zero,mm_zero,xor_nil,tr_mul,tr_k,nil_xor]
  have n : mm (sl (k q)) (tr u) = 0 ↔ tr u = 0 := by
    constructor
    · intro h
      rw [←one_mm (tr u),←adj_mul (sl (k q)) (det_sl _),mm_assoc,h,mm_zero]
    · intro h
      rw [h,mm_zero]
  simp only [diag,b,e,n,determinant_mul,det_sl,u_fm,printedPair,code_eq,normalized]

theorem rotate_mul (q g : Q) : rotate q * (k q * g) = k q * (q * g) := by
  simp [rotate,mul_assoc]

theorem cost_rotate (q g : Q) (j : Fin 3) :
    cost c b (rotate q) (k q * g) j = cost c b q g j := by
  have sq : (rotate q)^2 = k q * q^2 * (k q)⁻¹ := conj_pow
  have orbit (a : Q) : (rotate q)^2 * (k q * a) = k q * (q^2 * a) := by
    rw [sq]
    simp [mul_assoc]
  simp only [cost,linearCost,rotate_mul,orbit,scalar_inv]
  rw [sq,diag_inv,diag_inv]

#print axioms cost_table
#print axioms cost_rotate
#print axioms rotate_mem

end
end Kourovka2049
