import CertificateData
import MaskSoundness

/-!
The final group uses the twelve rows below, with the bit order from
the paper. This module proves that the polynomial witness gives exactly
the printed scalars and the same correction on every relevant square.
-/

namespace BitColumns.Printed
open AffineRank AffineVoltage
open BitColumns.Example (witness)

def representative (h : Matrix) : Nat :=
  let a := mm 47 h
  let b := mm 47 a
  let c := mm 47 b
  let d := mm 47 c
  min h.toNat (min a.toNat (min b.toNat (min c.toNat d.toNat)))

def row (n : Nat) : Nat × Nat :=
  if n = 20 then (0x00000000000000000007881000,0x00000000000000000000000000) else
  if n = 21 then (0x00000000000000000007800000,0x00000000000000000000000000) else
  if n = 22 then (0x46202200000042000007881000,0x0000000000000007a2b004c860) else
  if n = 23 then (0x08aae4756eaaa102d4d7800000,0x00000000000000000000000000) else
  if n = 44 then (0x04402002010102100007800400,0x0000000000000000008004c860) else
  if n = 45 then (0x38824058040430600007840c01,0x00000000000000000000000000) else
  if n = 46 then (0x2e63a14e12e5bf1a9e67840c01,0x6aaaa0820080c2880000000000) else
  if n = 47 then (0x5b3d0bb8f2e38b5cb2b7800400,0x0000000000000000008004c860) else
  if n = 56 then (0x66610372770421005584840811,0x0000000000000006543004c860) else
  if n = 57 then (0x459f6264060266679eb4840811,0x5d550a0081010a96543004c860) else
  if n = 58 then (0x710283f1b1475a2d9ab4881010,0x04a6802a9846685dbe5004c860) else
  if n = 59 then (0x4f25279198889e18cfe4881010,0x0495802a9826583a1ce0000000) else
  (0,0)

def code (h : Matrix) (j : Nat) : Nat :=
  let z := row (representative h)
  if j = 0 then z.1 else if j = 2 then z.2 else 0

def pairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun i => ((List.range 8).filter (i < ·)).map fun j => (i,j)

def monomials (m : Nat) : Poly :=
  pairs.zipIdx.filterMap fun p =>
    if m.testBit p.2 then some (p.1.1,p.1.2,p.1.1,p.1.2) else none

/-- Nonzero singular matrices in increasing order of packed code. -/
def rankOne : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35, 48, 49, 50, 51, 64, 68, 72, 76, 80, 85, 90, 95, 96, 102, 107, 109, 112, 119, 121, 126, 128, 132, 136, 140, 144, 151, 153, 158, 160, 165, 170, 175, 176, 182, 187, 189, 192, 196, 200, 204, 208, 214, 219, 221, 224, 231, 233, 238, 240, 245, 250, 255]

set_option maxHeartbeats 4000000 in
theorem rankOne_exact :
    rankOne = (List.range 256).filter (fun n => n != 0 && det (BitVec.ofNat 8 n) == 0) :=
  by decide +kernel

def columns : V := fun j => if j < 8 then column 8 j else 0

theorem columns_enc (y : Matrix) : Enc y.toNat columns y := by
  intro k
  by_cases hk : k < 8
  · unfold columns
    rw [if_pos hk, column_bit _ _ _ y.isLt hk]
    rfl
  · unfold columns
    rw [if_neg hk, BitVec.getLsbD_ge _ _ (Nat.le_of_not_lt hk)]
    simp

/-- At each stage a bit either stays in place or is taken from the
position d steps to the left. This permits a simultaneous comparison
of all 75 rank-one inputs for each edge label. -/
private def route : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | (d,a) :: xs, i => route xs (if a.testBit i then d+i else i)

private def gather : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (d,a) :: xs, w =>
    let v := gather xs w
    v ^^^ ((v ^^^ (v >>> d)) &&& a)

private theorem gather_bit (xs : List (ℕ × ℕ)) (w i : ℕ) :
    (gather xs w).testBit i = w.testBit (route xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨d,a⟩ := p
    simp only [gather, route, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, ih]
    cases h : a.testBit i <;> simp [h]

/-- A routing table sorted by descending jump length.
The following theorem checks this literal table against the singular
matrix list, independently of how the masks were found. -/
private def jumps : List (ℕ × ℕ) :=
  [(128, 0x7fffe00000000000000),
   (64, 0x1fffff000000000),
   (32, 0x7f0000000000000000001ff8000000000000000000ff8000000),
   (16, 0x6000000000f8000000001f0000000007e000000000f8000000007800000),
   (8, 0x1c0000e0000700001c0000e000070000180000e00007000078000780000),
   (4, 0x401002008010040080100200c0100400c0100600c0100400800000078000000),
   (2, 0x1006100420061000000010042000100610000004200000000000000000),
   (1, 0x42108040900080809000c2108040808080409000c2108080800780078007ffff)]

set_option maxHeartbeats 4000000 in
private theorem jumps_checked :
    rankOne.zipIdx.all (fun p => decide (p.2 < 75 ∧ route jumps p.2 = p.1)) = true := by
  decide +kernel

private theorem agree_bit {m w : ℕ} (e : gather jumps w &&& mask 75 = m >>> 28)
    (a j : ℕ) (h : (a,j) ∈ rankOne.zipIdx) : w.testBit a = m.testBit (28+j) := by
  have pinned : j < 75 ∧ route jumps j = a :=
    of_decide_eq_true (List.all_eq_true.mp jumps_checked _ h)
  have hit := congrArg (fun x : ℕ => x.testBit j) e
  simpa only [Nat.testBit_and,mask_bit,decide_eq_true pinned.1,Bool.and_true,gather_bit,
     pinned.2,Nat.testBit_shiftRight] using hit


def same (h : Matrix) (j : Nat) : Bool :=
  let labels := witness.atEdge h j
  let y := left h columns
  let m := code h j
  let parity := if j = 0 then columns 0 ^^^ columns 1 else 0
  let beta := eval labels.pair y
  eval labels.low y == parity &&
    eval labels.high y == eval (monomials m) columns &&
    (gather jumps beta &&& mask 75) == (m >>> 28)

def compare (h : Matrix) := same h 0 && same h 1 && same h 2

set_option maxHeartbeats 50000000

private theorem block0 :
    List.all ([20, 21, 22, 23, 44, 45, 46, 47, 56, 57] : List Matrix) compare = true := by decide +kernel

private theorem block1 :
    List.all ([58, 59, 65, 69, 73, 77, 81, 84, 91, 94] : List Matrix) compare = true := by decide +kernel

private theorem block2 :
    List.all ([97, 103, 106, 108, 113, 118, 120, 127, 131, 135] : List Matrix) compare = true := by decide +kernel

private theorem block3 :
    List.all ([139, 143, 147, 148, 154, 157, 163, 166, 169, 172] : List Matrix) compare = true := by decide +kernel

private theorem block4 :
    List.all ([179, 181, 184, 190, 194, 198, 202, 206, 210, 212] : List Matrix) compare = true := by decide +kernel

private theorem block5 :
    List.all ([217, 223, 226, 229, 235, 236, 242, 247, 248, 253] : List Matrix) compare = true := by decide +kernel

theorem checked : linearParts.all compare = true := by
  change List.all ([20, 21, 22, 23, 44, 45, 46, 47, 56, 57] ++
    [58, 59, 65, 69, 73, 77, 81, 84, 91, 94] ++
    [97, 103, 106, 108, 113, 118, 120, 127, 131, 135] ++
    [139, 143, 147, 148, 154, 157, 163, 166, 169, 172] ++
    [179, 181, 184, 190, 194, 198, 202, 206, 210, 212] ++
    [217, 223, 226, 229, 235, 236, 242, 247, 248, 253]) compare = true
  simp only [List.all_append, block0, block1, block2, block3, block4, block5]
  rfl

/-- Bit 0 is the low bit of the first matrix entry. -/
def printedDigit (h : Matrix) (j : Fin 3) (y : Matrix) : ZMod 4 :=
  digit (if j.val = 0 then y.getLsbD 0 ^^ y.getLsbD 1 else false)
    (point (monomials (code h j.val)) y)

def printedPair (h : Matrix) (j : Fin 3) (y : Matrix) : ZMod 2 :=
  bit2 ((code h j.val).testBit (28 + rankOne.idxOf y.toNat))

private theorem rank_index (y : Matrix) (hs : det y = 0) (hn : y ≠ 0) :
    (y.toNat,rankOne.idxOf y.toNat) ∈ rankOne.zipIdx := by
  have mem : y.toNat ∈ rankOne := by
    rw [rankOne_exact,List.mem_filter,List.mem_range]
    have nz : y.toNat ≠ 0 := fun e => hn (BitVec.eq_of_toNat_eq e)
    exact ⟨bound8 y,by simp [nz,hs]⟩
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [List.mem_zipIdx_iff_getElem?]
  change rankOne[rankOne.idxOf y.toNat]? = some y.toNat
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

private theorem raw_check (h : Matrix) (hh : det h = 1) (j : Fin 3) (y : Matrix) :
    let z := witness.atEdge h j.val
    digit (point z.low (mm h y)) (point z.high (mm h y)) = printedDigit h j y ∧
    (det y = 0 → y ≠ 0 → coeff witness (mm h y) h j = printedPair h j y) := by
  have all := List.all_eq_true.mp checked h (linear_complete h hh)
  simp only [compare,Bool.and_eq_true] at all
  have hj : same h j.val = true := by
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases this with hz|hz|hz
    · rw [hz]; exact all.1.1
    · rw [hz]; exact all.1.2
    · rw [hz]; exact all.2
  simp only [same,Bool.and_eq_true,beq_iff_eq] at hj
  let i := y.toNat
  have hy : Enc i columns y := columns_enc y
  have hm : Enc i (left h columns) (mm h y) := left_enc h hy
  constructor
  · have hlo := congrArg (fun n : Nat => n.testBit i) hj.1.1
    have hhi := congrArg (fun n : Nat => n.testBit i) hj.1.2
    simp only [eval_bit hm,eval_bit hy] at hlo hhi
    unfold printedDigit
    rw [hlo,hhi]
    by_cases hz : j.val = 0 <;> simp [hz,Nat.testBit_xor,hy 0,hy 1]
  · intro hs hn
    have hbit := agree_bit hj.2 _ _ (rank_index y hs hn)
    have idx : i = y.toNat := rfl
    have hm' : Enc y.toNat (left h columns) (mm h y) := idx ▸ hm
    rw [eval_bit hm'] at hbit
    exact congrArg bit2 hbit

private theorem undo (h : Matrix) (hh : det h = 1) (g : Matrix) :
    mm h (mm (adj h) g) = g := by
  have invol : adj (adj h) = h := by simp only [adj,p00,p01,p10,p11,p_eta]
  have inv := adj_mul (adj h) ((adj_det h).trans hh)
  rw [invol] at inv
  rw [←mm_assoc,inv,one_mm]

theorem scalar_agrees (g : Q) (j : Fin 3) : scalar witness g j =
    printedDigit (sl g) j (mm (adj (sl g)) (tr g)) := by
  have h := (raw_check (sl g) (det_sl g) j (mm (adj (sl g)) (tr g))).1
  rw [undo _ (det_sl g)] at h
  exact h

theorem pair_agrees (g : Q) (j : Fin 3) (t : Matrix)
    (ht : det t = 0) (hn : t ≠ 0) :
    coeff witness t (sl g) j = printedPair (sl g) j (mm (adj (sl g)) t) := by
  have hs : det (mm (adj (sl g)) t) = 0 := by rw [determinant_mul,ht,fm_z]
  have nz : mm (adj (sl g)) t ≠ 0 := by
    intro h
    apply hn
    rw [←undo _ (det_sl g) t,h,mm_zero]
  have h := (raw_check (sl g) (det_sl g) j (mm (adj (sl g)) t)).2 hs nz
  rw [undo _ (det_sl g)] at h
  exact h

private theorem mm_left_xor (a b c : Matrix) :
    mm (a ^^^ b) c = mm a c ^^^ mm b c := by
  have lin (v : Column) : act (a ^^^ b) v = act a v ^^^ act b v := by
    simp only [act,a00,a01,a10,a11,xor_get,add_fm,c_xor]
    congr 1 <;> ac_rfl
  apply column_ext
  · simp only [col1_mul,col1_xor,lin]
  · simp only [col2_mul,col2_xor,lin]

theorem square_singular (q : Q) (hq : q^4 = 1) : det (tr (q^2)) = 0 := by
  have sq : mm (sl q) (sl q) = oneMat := by
    simpa only [pow_two,sl_mul] using sl_pow_four q hq
  have nilp : mm (oneMat ^^^ sl q) (oneMat ^^^ sl q) = 0 := by
    rw [mm_left_xor,one_mm,mm_xor,mm_one,sq,BitVec.xor_comm (sl q) oneMat,BitVec.xor_self]
    rfl
  have ht := congrArg det nilp
  rw [determinant_mul] at ht
  have no_sq : ∀ a : F4, fm a a = det 0 → a = 0 := by decide +kernel
  have hd := no_sq _ ht
  have he : tr (q^2) = mm (oneMat ^^^ sl q) (tr q) := by
    rw [pow_two,tr_mul,mm_left_xor,one_mm]
  rw [he,determinant_mul,hd,z_fm]

theorem correction_agrees (q g : Q) (j : Fin 3) (hq : q^4 = 1) :
    diag (coeff witness) (q^2) (g,j) =
      if tr (q^2) = 0 then 0
      else printedPair (sl g) j (mm (adj (sl g)) (tr (q^2))) := by
  unfold diag
  by_cases hz : tr (q^2) = 0
  · rw [if_pos hz,if_pos hz]
  · rw [if_neg hz,if_neg hz]
    exact pair_agrees g j _ (square_singular q hq) hz

#print axioms scalar_agrees
#print axioms correction_agrees
end BitColumns.Printed
