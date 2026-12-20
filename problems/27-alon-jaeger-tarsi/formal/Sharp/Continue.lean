import Sharp.Moments
import Sharp.Offset
import Sharp.Surject

/-!
# Polynomial solutions with vanishing auxiliary offsets at the centre

The offsets encode complex coefficients using translates of the real
character. Only the offset zero carries weight at the initial point.
-/
namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section

variable {p h : ℕ} [Fact p.Prime] {z : ℝ}

def seed (z : ℝ) (b : ZMod p) (a : ZMod p × ZMod p) : ℝ :=
  if a.2 = 0 then wave z (a.1*b)^(p-3) else 0

def system (z : ℝ) (b : ZMod p) (T : ZMod p → ℝ[X])
    (i : R p) (a : ZMod p × ZMod p) :=
  T a.1 ^ i.1.val * Polynomial.C (wave z (a.1*b+a.2+offset i.2))

def powers (T : ZMod p → ℝ[X]) (x : ℝ) (a : ZMod p) (i : Fin h) : ℝ :=
  (T a).eval x ^ i.val

lemma sys_eval (z : ℝ) (b : ZMod p) (T : ZMod p → ℝ[X]) (x : ℝ)
    (i : R p) (a : ZMod p × ZMod p) :
    (system z b T i a).eval x = moments z b (fun a => (T a).eval x) i a := by
  simp [system,moments]

lemma solution (odd : p = 2*h+1) (hp : 5 ≤ p) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (lt : z < 2)
    (b : ZMod p) (nb : b ≠ 0) (T : ZMod p → ℝ[X]) (c : ℝ)
    (at_c : ∀ a, (T a).eval c = tau z (a*b)) :
    ∃ g : ZMod p → ZMod p → ℝ[X],
      (∀ a u, (g a u).eval c = seed z b (a,u)) ∧
      ∀ x, Bal (wave z) b (powers (h:=h) T x) (fun a u => (g a u).eval x) := by
  have reg : FullRows (fun i a => (system z b T i a).eval c) := by
    simp only [sys_eval]
    apply distinct_full odd (nonunit odd root decr hp)
    intro a d e
    dsimp only at e
    rw [at_c,at_c] at e
    exact mul_right_cancel₀ nb (tau_inj odd root decr e)
  have sol (i : R p) : atPoint (system z b T) c (seed z b) i = 0 := by
    rw [atPoint,Fintype.sum_prod_type]
    simp only [sys_eval,moments,seed,mul_ite,mul_zero,Fintype.sum_ite_eq',
      add_zero,at_c]
    exact initial odd root decr lt i.1.val (by omega) b nb (offset i.2)
  obtain ⟨G,start,valid⟩ := through (system z b T) c reg (seed z b) sol
  refine ⟨fun a u => G (a,u),fun a u => start (a,u),?_⟩
  intro x i j t
  let W (a : ZMod p × ZMod p) := (G a).eval x * powers T x a.1 i * powers T x a.1 j
  let Y (a : ZMod p × ZMod p) := a.1*b+a.2
  have aux (d : Bool) : ∑ a, W a * wave z (Y a + offset d) = 0 := by
    let k : Fin (p-2) := ⟨i.val+j.val,by omega⟩
    have q := congrArg (eval x) (valid (k,d))
    simp only [act,system,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_zero,k,pow_add] at q
    rw [← q]
    apply Fintype.sum_congr
    intro a
    unfold W Y powers
    ring
  exact all_shifts odd root Y W (aux false) (aux true) t

variable {I : Type} [Fintype I] [DecidableEq I]

def Q (C : ZMod p → ℝ) (g : I → ZMod p → ZMod p → ℝ[X]) (s : I → ZMod p) : ℝ[X] :=
  ∑ u : I → ZMod p, (∏ i, g i (s i) (u i)) * Polynomial.C (C (∑ i, u i))

lemma sector_open (odd : p=2*h+1) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (b : I → ZMod p)
    (g : I → ZMod p → ZMod p → ℝ[X]) (c : ℝ)
    (start : ∀ i a u, (g i a u).eval c = seed z (b i) (a,u)) :
    Near c (fun x => ∀ s, 0 < zeta (wave z) (fun i a u => (g i a u).eval x) s) := by
  apply Near.all
  intro s
  have val (x : ℝ) : (Q (wave z) g s).eval x =
      zeta (wave z) (fun i a u => (g i a u).eval x) s := by
    simp only [Q,eval_finset_sum,eval_mul,eval_prod,eval_C,zeta]
  have init : 0 < (Q (wave z) g s).eval c := by
    rw [val,zeta,sum_eq_single (0 : I → ZMod p)]
    · simp only [Pi.zero_apply,start,seed,if_true,sum_const_zero,wave_zero,mul_one]
      suffices all : ∀ S : Finset I, 0 < ∏ i ∈ S, wave z (s i*b i)^(p-3) from all univ
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S n ih =>
        rw [prod_insert n]
        apply mul_pos _ ih
        rw [show p-3=2*(h-1) by omega,pow_mul]
        exact pow_pos (sq_pos_of_ne_zero (cos_ne odd root decr _)) _
    · intro u _ n
      obtain ⟨i,ne⟩ := Function.ne_iff.mp n
      have zero : (g i (s i) (u i)).eval c = 0 := by
        rw [start,seed,if_neg (show u i ≠ 0 from ne)]
      rw [prod_eq_zero (mem_univ i) zero,zero_mul]
    simp
  exact (positive _ init).imp fun x hx => (val x) ▸ hx

#print axioms solution
#print axioms sector_open
end
end AJT.Weights.Path.Sector
