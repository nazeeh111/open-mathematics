import Generic.LocalPaths

/-!
# Complementary graphs

The matrices [I, T] and [-Tᵀ, I] have orthogonal row spaces.
Weighted sums of the mixed terms vanish for every parameter. At
a matching permutation, both diagonal blocks become diagonal.
-/
namespace AJT.Weights.Path.Sharp
open Finset Polynomial
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Double (J : Type) := J ⊕ J

def idx : Double J → J := Sum.elim id id

variable {R : Type} [CommRing R]

def U (T : J → J → R) (a : Double J) (i : J) : R := match a with
  | .inl k => if k=i then 1 else 0
  | .inr k => T i k

def V (T : J → J → R) (a : Double J) (i : J) : R := match a with
  | .inl k => -T k i
  | .inr k => if k=i then 1 else 0

lemma orthogonal (T : J → J → R) (i j : J) :
    ∑ a, U T a i * V T a j = 0 := by
  simp [Fintype.sum_sum_type,U,V,ite_mul,mul_ite]

def part (T : J → J → R) (s : J → R) (a : Double J) : Double J → R :=
  Sum.elim (U T a) (fun i => s (idx a) * V T a i)

def dir (T : J → J → R) (s : J → R) (a : Double J) (b : Bool) : Double J → R :=
  Sum.elim (U T a) (fun i => (if b then -1 else 1) * s (idx a) * V T a i)

def block (T : J → J → R) (s w c : J → R) (i j : Double J) : R :=
  if i.isLeft = j.isLeft then
    -2 * ∑ a, (w (idx a)*c (idx a)) * part T s a i * part T s a j
  else 0

lemma symm (T : J → J → R) (s w c : J → R) (i j : Double J) :
    block T s w c i j = block T s w c j i := by
  unfold block
  by_cases h : i.isLeft = j.isLeft
  · rw [if_pos h,if_pos h.symm]
    congr 1
    apply Fintype.sum_congr
    intro a
    ring
  rw [if_neg h,if_neg (Ne.symm h)]

def matchAt (r : J → J) (i j : J) : ℝ := if j = r i then 1 else 0

lemma top (r : J → J) (s w c : J → ℝ) (i j : J) :
    block (matchAt r) s w c (.inl i) (.inl j) =
      -2 * ((if i=j then w i * c i else 0) +
        (if r i=r j then w (r i) * c (r i) else 0)) := by
  simp [block,part,U,idx,Fintype.sum_sum_type,matchAt,mul_ite,ite_mul,and_comm]
  split_ifs <;> simp_all

lemma bottom (r : J → J) (ir : Function.Involutive r)
    (s w c : J → ℝ) (ss : ∀ i, s i * s i = 1) (i j : J) :
    block (matchAt r) s w c (.inr i) (.inr j) =
      -2 * ((if r i=r j then w (r i) * c (r i) else 0) +
        (if i=j then w i * c i else 0)) := by
  have re (i k : J) : i = r k ↔ k = r i := by
    constructor <;> rintro eq <;> subst_vars <;> simp [ir _]
  have aux (i : J) (x y : ℝ) :
      w i*c i*(s i*x)*(s i*y) = w i*c i*x*y := by
    linear_combination (w i*c i*x*y) * ss i
  simp only [block,Sum.isLeft_inr,if_true,part,Sum.elim_inr,aux,
    Fintype.sum_sum_type,idx,Sum.elim_inl,id_eq,V,matchAt]
  convert top r s w c i j using 1
  · simp only [block,Sum.isLeft_inl,if_true,part,Sum.elim_inl,
      Fintype.sum_sum_type,idx,Sum.elim_inr,id_eq,U,matchAt]
    rw [add_comm]
    simp only [mul_neg,neg_mul,neg_neg,re i,re j]
  rw [add_comm]

lemma matched (r : J → J) (ir : Function.Involutive r)
    (s w c : J → ℝ) (ss : ∀ i, s i * s i = 1)
    (neg : ∀ i, w i*c i + w (r i)*c (r i) < 0) :
    (∀ i j, i ≠ j → block (matchAt r) s w c i j = 0) ∧
    (∀ i, 0 < block (matchAt r) s w c i i) := by
  constructor
  · rintro (i|i) (j|j) n
    · simp [top,ir.injective.eq_iff,show i≠j from fun e => n (by rw [e])]
    · simp [block]
    · simp [block]
    simp [bottom r ir _ _ _ ss,ir.injective.eq_iff,show i≠j from fun e => n (by rw [e])]
  rintro (i|i)
  · simp only [top,if_true]
    exact mul_pos_of_neg_of_neg (by norm_num) (neg i)
  simp only [bottom r ir _ _ _ ss,if_true]
  exact mul_pos_of_neg_of_neg (by norm_num) (by rw [add_comm]; exact neg i)

def atVal {I : Type} (u : I → ℝ[X]) (x : ℝ) (i : I) := (u i).eval x

lemma eval_block (T : J → J → ℝ[X]) (s w : J → ℝ[X]) (c : J → ℝ)
    (i j : Double J) (x : ℝ) :
    (block T s w (fun k => Polynomial.C (c k)) i j).eval x =
      block (evalDir T x) (atVal s x) (atVal w x) c i j := by
  have val (a i : Double J) :
      (part T s a i).eval x = part (evalDir T x) (atVal s x) a i := by
    rcases i with i|i <;> rcases a with a|a <;>
      simp [part,U,V,evalDir,atVal,apply_ite (eval x)]
  unfold block
  split
  · simp [eval_finset_sum,val,atVal]
  simp

def weight (s : J → ℝ[X]) (e w : J → ℝ) (i : J) : ℝ[X] :=
  Polynomial.C (w i) * ∏ j ∈ univ.erase i, (s j * Polynomial.C (e j))

lemma center_weight (s : J → ℝ[X]) (e w : J → ℝ) (ee : ∀ i, e i*e i=1)
    (x : ℝ) (he : atVal s x=e) : atVal (weight s e w) x = w := by
  funext i
  have evals (j : J) := congrFun he j
  have val (j : J) : (s j).eval x = e j := evals j
  simp [atVal,weight,eval_prod,val,ee]

lemma mixed (s : J → ℝ[X]) (e w q : J → ℝ) (ee : ∀ i, e i*e i=1)
    (wc : ∀ i, w i * e i * q i = 1) (x : ℝ) :
    ∃ y : ℝ, ∀ i, atVal (weight s e w) x i * atVal s x i * q i = y := by
  refine ⟨∏ j, (s j).eval x * e j,?_⟩
  intro i
  rw [atVal,weight,eval_mul,eval_C,eval_prod,atVal,
    ← prod_erase_mul _ _ (mem_univ i)]
  simp only [eval_mul,eval_C]
  have v : w i * q i = e i := by
    linear_combination e i * wc i - (w i * q i) * ee i
  linear_combination ((∏ j ∈ univ.erase i, (s j).eval x * e j) * (s i).eval x) * v

#print axioms matched
#print axioms mixed
end
end AJT.Weights.Path.Sharp
