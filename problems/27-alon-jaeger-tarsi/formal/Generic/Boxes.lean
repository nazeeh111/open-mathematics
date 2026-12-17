import Generic.Right
import MatrixWeights.CyclicWeights
import MatrixWeights.TraceBounds

/-!
# Checking linear systems by integer enclosures
-/

namespace AJT.Weights.Path
open Finset
variable {n r k p h : ℕ}

structure Box where
  mid : ℤ
  rad : ℤ

namespace Box

def fits (q : ℤ) (B : Box) (x : ℝ) := |(2*q : ℝ)*x - B.mid| ≤ B.rad

def mul (s : ℤ) (B : Box) : Box := ⟨s*B.mid,|s| * B.rad⟩
def sub (B D : Box) : Box := ⟨B.mid - D.mid, B.rad+D.rad⟩

variable {q : ℤ} {B D : Box} {x y : ℝ}
lemma fits.mul (hb : fits q B x) (s : ℤ) : fits q (Box.mul s B) ((s : ℝ)*x) := by
  unfold fits at *
  simp only [Box.mul,Int.cast_mul,Int.cast_abs]
  rw [mul_left_comm, ← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma fits.sub (hb : fits q B x) (hd : fits q D y) : fits q (Box.sub B D) (x-y) := by
  unfold fits at *
  simp only [Box.sub,Int.cast_sub,Int.cast_add]
  rw [mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hb hd)

def approx (c e : ℕ → ℤ) [NeZero p] (x : ZMod p) : Box :=
  ⟨c (dist0 x),e (dist0 x)⟩

lemma trace [NeZero p] (odd : p = 2*h+1) (z : ℝ) (c e : ℕ → ℤ)
    (good : ∀ i, i ≤ h → |(q : ℝ)*C z i - c i| ≤ e i) (a : ZMod p) :
    fits q (approx c e a) (wave z a) := by
  simp only [fits,approx,wave]
  rw [show (2*q : ℝ)*(C z (dist0 a)/2) = (q : ℝ)*C z (dist0 a) by ring]
  exact good _ (by unfold dist0; omega)

def dot (M : Fin n → Box) (w : Fin n → ℤ) : Box :=
  ⟨sumF (fun i => w i * (M i).mid),sumF (fun i => |w i| * (M i).rad)⟩

lemma dot_fits (M : Fin n → Box) (v : Fin n → ℝ) (hv : ∀ i, fits q (M i) (v i))
    (w : Fin n → ℤ) :
    fits q (dot M w) (pairing v (fun i => w i)) := by
  simp only [fits,dot,pairing,sumF_eq,Int.cast_sum,Int.cast_mul,Int.cast_abs,
    mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_comm (v i)]
  have hi := (hv i).mul (w i)
  simpa only [fits,Box.mul,Int.cast_mul,Int.cast_abs] using hi

def close (q : ℤ) (B : Box) (target eps : ℤ) :=
  decide (|B.mid - (2*q)*target|+B.rad ≤ (2*q)*eps)
def above (q : ℤ) (B : Box) (target : ℤ) := decide ((2*q)*target+B.rad < B.mid)

lemma shrink (hq : 0 < q) (hb : fits q B x) {target eps : ℤ}
    (test : close q B target eps = true) : |x - target| ≤ (eps : ℝ) := by
  have pos : 0 < (2*q : ℝ) := mul_pos zero_lt_two (Int.cast_pos.mpr hq)
  apply (mul_le_mul_left pos).mp
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,mul_sub,← sub_add_sub_cancel _ (B.mid : ℝ)]
  apply (abs_add_le _ _).trans
  have ht := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true test)
  push_cast at ht
  exact (add_le_add hb le_rfl).trans ((add_comm _ _).le.trans ht)

lemma raiseBound (hq : 0 < q) (hb : fits q B x) {target : ℤ}
    (test : above q B target = true) : (target : ℝ) < x := by
  have pos : 0 < (2*q : ℝ) := mul_pos zero_lt_two (Int.cast_pos.mpr hq)
  have ht := (Int.cast_lt (R:=ℝ)).mpr (of_decide_eq_true test)
  push_cast at ht
  apply (mul_lt_mul_left pos).mp
  linarith only [ht,(abs_le.mp hb).1]
end Box

structure Witness (n r : ℕ) where
  w : Fin n → ℤ
  N : Fin r → Fin n → ℤ

def scale : ℤ := 10^30
def tolerance : ℤ := 10^9
def floorTest : ℤ := 10^19
def ceilingTest : ℤ := 10^36

def checkSystem (q : ℤ) (M : Fin r → Fin n → Box) (T : Fin k → Fin n → Box)
    (W : Witness n r) : Bool :=
  (allF fun i =>
     Box.close q (Box.dot (M i) W.w) 0 tolerance &&
     allF fun j => Box.close q (Box.dot (M i) (W.N j)) (if i=j then scale else 0) tolerance) &&
  (allF fun j =>
     Box.above q (Box.dot (T j) W.w) floorTest &&
     allF fun i => Box.close q (Box.dot (T j) (W.N i)) 0 ceilingTest)

theorem convert [NeZero r] {q : ℤ} (hq : 0 < q) (hr : r ≤ 6)
    (M : Fin r → Fin n → Box) (T : Fin k → Fin n → Box)
    (W : Witness n r) (test : checkSystem q M T W = true)
    (M' : Fin r → Fin n → ℝ) (T' : Fin k → Fin n → ℝ)
    (hm : ∀ i a, Box.fits q (M i a) (M' i a))
    (ht : ∀ j a, Box.fits q (T j a) (T' j a)) :
    FullRows M' ∧ ∃ z : Fin n → ℝ, (∀ i, pairing (M' i) z = 0) ∧
      ∀ j, 0 < pairing (T' j) z := by
  simp only [checkSystem,Bool.and_eq_true,allF_iff] at test
  have r6 : (r : ℝ) ≤ 6 := by
    exact_mod_cast hr
  apply certified M' (fun i a => W.N i a) (s := (scale : ℝ)) (e := (tolerance : ℝ))
    _ _ _ (fun a => W.w a) T' _ (u := (floorTest : ℝ)) (v := (ceilingTest : ℝ)) _ _ _ _
  · norm_num [scale,tolerance]; linarith
  · norm_num [tolerance]
  · intro i j
    simpa using Box.shrink hq (Box.dot_fits _ _ (hm i) _) ((test.1 i).2 j)
  · intro i
    simpa using Box.shrink hq (Box.dot_fits _ _ (hm i) _) (test.1 i).1
  · norm_num [ceilingTest]
  · norm_num [ceilingTest,scale,tolerance,floorTest]; linarith
  · intro j
    exact Box.raiseBound hq (Box.dot_fits _ _ (ht j) _) (test.2 j).1
  · intro j i
    simpa using Box.shrink hq (Box.dot_fits _ _ (ht j) _) ((test.2 j).2 i)

#print axioms convert
end AJT.Weights.Path
