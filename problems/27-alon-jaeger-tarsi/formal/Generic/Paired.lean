import Generic.LocalPaths

/-!
# An open set of positive weights at 11

The zero letter will carry a three-dimensional positive definite
matrix. For the five signed pairs we solve four linear equations.
The last twelve inequalities express strict diagonal dominance.
-/
noncomputable section
namespace AJT.Weights.Path.Paired
open Finset Polynomial

def arg (b : ZMod 11) (a : Fin 5) : ZMod 11 := (↑(a.val+1)) * b

def anti (z : ℝ) (x : ZMod 11) := wave z (x-1) - wave z (x+1)

def index (i : Fin 4) : Fin 3 := ⟨(i.val-1)%3, by omega⟩
def ix (j : Fin 17) : Fin 3 := ⟨((j.val-5)/4)%3,by omega⟩
def sign1 (j : Fin 17) : ℤ := if (j.val-5)%4 < 2 then -1 else 1
def sign2 (j : Fin 17) : ℤ := if (j.val-5)%2 = 0 then -1 else 1

def factor {R : Type} [CommRing R] (v : Fin 5 → Fin 3 → R) (j : Fin 17) (a : Fin 5) : R :=
  let i := ix j
  (- (v a i * (v a i + (sign1 j : R) * v a (i+1) + (sign2 j : R) * v a (i+2))))

def M (z : ℝ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℝ) (i : Fin 4) (a : Fin 5) :=
  if i=0 then wave z (arg b a) else u a (index i) * anti z (arg b a)

def T (z : ℝ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℝ) (j : Fin 17) (a : Fin 5) :=
  if j.val < 5 then (if j.val=a.val then 1 else 0)
  else factor u j a * wave z (arg b a)

def MB (c e : ℕ → ℤ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℤ)
    (i : Fin 4) (a : Fin 5) : Box :=
  if i=0 then Box.approx c e (arg b a) else
    Box.mul (u a (index i)) ((Box.approx c e (arg b a-1)).sub (Box.approx c e (arg b a+1)))

def TB (q : ℤ) (c e : ℕ → ℤ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℤ)
    (j : Fin 17) (a : Fin 5) : Box :=
  if j.val < 5 then ⟨if j.val=a.val then 2*q else 0,0⟩
  else Box.mul (factor u j a) (Box.approx c e (arg b a))

def check (q : ℤ) (c e : ℕ → ℤ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℤ)
    (W : Witness 5 4) : Bool := checkSystem q (MB c e b u) (TB q c e b u) W

theorem at_integer {q : ℤ} (hq : 0 < q)
    (z : ℝ) (c e : ℕ → ℤ) (good : ∀ i, i ≤ 5 → |(q : ℝ)*C z i - c i| ≤ e i)
    (b : ZMod 11) (v : Fin 5 → Fin 3 → ℤ) (W : Witness 5 4)
    (ok : check q c e b v W = true) :
    FullRows (M z b (fun a i => v a i)) ∧
      Feasible (M z b (fun a i => v a i)) (T z b (fun a i => v a i)) := by
  have tr := Box.trace (p:=11) rfl z c e good
  apply AJT.Weights.Path.convert hq (by decide) (MB c e b v) (TB q c e b v) W ok
  · intro i a
    by_cases h : i=0
    · simpa [M,MB,h] using tr (arg b a)
    simpa [M,MB,h,anti] using
      ((tr (arg b a-1)).sub (tr (arg b a+1))).mul (v a (index i))
  · intro j a
    by_cases h : j.val < 5
    · by_cases e0 : j.val=a.val <;> simp [Box.fits,T,TB,h,e0]
    simpa only [T,TB,if_neg h,factor,Int.cast_neg,Int.cast_mul,Int.cast_add] using
      (tr (arg b a)).mul (factor v j a)

lemma open_feasible (z : ℝ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℝ[X]) (x : ℝ)
    (ok : FullRows (M z b (evalDir u x)) ∧
      Feasible (M z b (evalDir u x)) (T z b (evalDir u x))) :
    Near x (fun y => Feasible (M z b (evalDir u y)) (T z b (evalDir u y))) := by
  let N (i : Fin 4) (a : Fin 5) :=
    if i=0 then Polynomial.C (wave z (arg b a))
    else u a (index i) * Polynomial.C (anti z (arg b a))
  let S (j : Fin 17) (a : Fin 5) :=
    if j.val < 5 then (if j.val=a.val then (1 : ℝ[X]) else 0)
    else factor u j a * Polynomial.C (wave z (arg b a))
  have nval (y : ℝ) : rowsAt N y = M z b (evalDir u y) := by
    funext i a
    by_cases hi : i=0 <;> simp [rowsAt,N,M,evalDir,hi]
  have sval (y : ℝ) : rowsAt S y = T z b (evalDir u y) := by
    funext j a
    by_cases hj : j.val < 5
    · by_cases h : j.val=a.val <;> simp [rowsAt,S,T,hj,h]
    simp [rowsAt,S,T,evalDir,hj,factor]
  have H := persistent N S x (by rw [nval]; exact ok.1)
    (by rw [nval,sval]; exact ok.2)
  simpa only [nval,sval] using H

def block (z : ℝ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℝ) (w : Fin 5 → ℝ)
    (i j : Fin 3) := ∑ a, -(u a i * u a j) * wave z (arg b a) * w a

lemma block_symm (z : ℝ) (b : ZMod 11) (u : Fin 5 → Fin 3 → ℝ) (w : Fin 5 → ℝ)
    (i j : Fin 3) : block z b u w i j = block z b u w j i := by
  unfold block
  apply Fintype.sum_congr
  intro a
  rw [mul_comm (u a i)]

lemma weights_pos {z : ℝ} {b : ZMod 11} {u : Fin 5 → Fin 3 → ℝ} {w : Fin 5 → ℝ}
    (test : ∀ j, 0 < pairing (T z b u j) w) (a : Fin 5) : 0 < w a := by
  have h := test ⟨a.val,by omega⟩
  simpa [pairing,T,a.isLt,ite_mul,Fin.val_inj] using h

lemma dominant {z : ℝ} {b : ZMod 11} {u : Fin 5 → Fin 3 → ℝ} {w : Fin 5 → ℝ}
    (test : ∀ j, 0 < pairing (T z b u j) w) (i : Fin 3) :
    |block z b u w i (i+1)| + |block z b u w i (i+2)| < block z b u w i i := by
  let H := block z b u w
  have aux (j : Fin 17) (hj : ¬ j.val < 5) :
      0 < H (ix j) (ix j) + (sign1 j : ℝ) * H (ix j) (ix j+1) +
        (sign2 j : ℝ) * H (ix j) (ix j+2) := by
    apply lt_of_lt_of_eq (test j)
    simp only [pairing,T,if_neg hj,H,block,mul_sum,← sum_add_distrib]
    apply Fintype.sum_congr
    intro a
    unfold factor
    ring
  have signs : ∀ (k : Fin 3) (s t : Bool), ∃ j : Fin 17, (¬ j.val < 5) ∧ ix j = k ∧
      sign1 j = (if s then -1 else 1) ∧ sign2 j = (if t then -1 else 1) := by decide +kernel
  obtain ⟨j,hj,e,f,g⟩ := signs i (decide (0 ≤ H i (i+1))) (decide (0 ≤ H i (i+2)))
  have sign (x : ℝ) : ((if decide (0 ≤ x) then (-1 : ℤ) else 1 : ℤ) : ℝ) * x = -|x| := by
    by_cases hx : 0 ≤ x
    · simp [hx,abs_of_nonneg hx]
    · simp [hx,abs_of_neg (lt_of_not_ge hx)]
  have h := aux j hj
  rw [e,f,g,sign,sign] at h
  change |H i (i+1)| + |H i (i+2)| < H i i
  linarith

#print axioms dominant
end AJT.Weights.Path.Paired
