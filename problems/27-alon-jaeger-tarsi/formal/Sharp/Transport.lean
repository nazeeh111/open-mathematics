import Sharp.Continue
import Sharp.PolyRank

/-!
# Polynomial tensor tests

If a test polynomial vanishes on one fibre, the local equations
transport the vanishing to its translate. An interval suffices for
the transported polynomial to vanish identically.
-/

namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {z : ℝ} {I X : Type}
  [Fintype I] [DecidableEq I] [AddCommGroup X] [Module (ZMod p) X] [Fintype X]

abbrev Curve (p : ℕ) (I : Type) := I → ZMod p → ℝ[X]

def entry (T : Curve p I) (s : I → ZMod p) (d : I → Fin h) : ℝ[X] :=
  ∏ i, T i (s i) ^ (d i).val

def polyForm (T : Curve p I) (v : (I → Fin h) → ℝ[X]) (s : I → ZMod p) :=
  ∑ d, v d * entry T s d

def realizes (T : Curve p I) (L : I → X →ₗ[ZMod p] ZMod p)
    (v : (I → Fin h) → ℝ[X]) (w : X →ₗ[ZMod p] ZMod p) :=
  ∃ s, total L s = w ∧ polyForm T v s ≠ 0

omit [Fact p.Prime] in
lemma eval_form (T : Curve p I) (v : (I → Fin h) → ℝ[X]) (s : I → ZMod p) (x : ℝ) :
    (polyForm T v s).eval x =
      form (fun i => powers (T i) x) (fun d => (v d).eval x) s := by
  simp only [polyForm,form,entry,powers,eval_finset_sum,eval_prod,eval_pow,eval_mul]

lemma transport (odd : p = 2*h+1) (hp : 5 ≤ p) (root : C z (h+1) = C z h)
    (decr : ∀ i, i < h → C z (i+1) < C z i) (lt : z < 2)
    (L : I → X →ₗ[ZMod p] ZMod p) (R : X →ₗ[ZMod p] ZMod p)
    (b : I → ZMod p) (nb : ∀ i, b i ≠ 0) (T : Curve p I) (c : ℝ)
    (at_c : ∀ i a, (T i a).eval c = tau z (a*b i))
    (hit : ∀ x, R x ≠ 0 → ∃ i, L i x = b i)
    (v : (I → Fin h) → ℝ[X]) (w : X →ₗ[ZMod p] ZMod p) (a : ZMod p) :
    realizes T L v (w+a • R) ↔ realizes T L v w := by
  classical
  choose g start bal using fun i =>
    solution odd hp root decr lt (b i) (nb i) (T i) c (at_c i)
  have near := sector_open odd root decr b g c start
  let live (y : X →ₗ[ZMod p] ZMod p) (x : ℝ) :=
    ∃ s, total L s = y ∧ (polyForm T v s).eval x ≠ 0
  have all : Near c (fun x => live (w+a • R) x ↔ live w x) := by
    apply near.imp
    intro x pos
    simp only [live,eval_form]
    exact move_at (wave z) (wave_mean z odd root lt.ne) L R b hit
      (fun i r u => (g i r u).eval x) (fun i => powers (T i) x)
      (fun i => bal i x) pos (fun d => (v d).eval x) w a
  have transfer (y y' : X →ₗ[ZMod p] ZMod p)
      (n : Near c (fun x => live y x → live y' x)) :
      realizes T L v y → realizes T L v y' := by
    rintro ⟨s,e,k⟩
    by_contra no
    apply k
    apply vanishes (c:=c)
    apply n.imp
    intro x h0
    by_contra hx
    obtain ⟨u,r,q⟩ := h0 ⟨s,e,hx⟩
    exact no ⟨u,r,fun eq => q (by rw [eq,eval_zero])⟩
  exact ⟨transfer _ _ (all.imp fun _ eq => eq.mp), transfer _ _ (all.imp fun _ eq => eq.mpr)⟩

lemma powers_dual (hh : 0<h) (le : h ≤ p) (T : ZMod p → ℝ[X]) (x : ℝ)
    (inj : Function.Injective (fun a => (T a).eval x)) :
    Dual (powers (h:=h) T x) := by
  have rows : FullRows (fun i a => powers (h:=h) T x a i) := by
    apply gram_surjective
    intro f g
    have base : poly f = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
      · intro a
        rw [eval_poly]
        exact g a
      rw [ZMod.card]
      exact (poly_degree f hh).trans_le le
    exact poly_zero f base
  choose v hv using fun i => rows (fun j => if j=i then 1 else 0)
  refine ⟨fun a i => v i a,fun i j => ?_⟩
  have t := hv i j
  by_cases e : i=j
  · simpa only [e,if_true,mul_comm] using t
  simpa only [if_neg e,if_neg (Ne.symm e),mul_comm] using t

omit [DecidableEq I] in
lemma near_dual (hh : 0<h) (le : h ≤ p) (T : Curve p I) (c : ℝ)
    (inj : ∀ i, Function.Injective (fun a => (T i a).eval c)) :
    Near c (fun x => ∀ i, Dual (powers (h:=h) (T i) x)) := by
  have each (i : I) (a b : ZMod p) :
      Near c (fun x => (T i a).eval x = (T i b).eval x → a=b) := by
    by_cases e : a=b
    · exact Near.of_all (fun _ _ => e)
    have pos : 0 < (((T i a - T i b)^2).eval c) := by
      rw [eval_pow,eval_sub]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr ((inj i).ne e))
    apply (positive _ pos).imp
    intro x hx eq
    rw [eval_pow,eval_sub,eq,sub_self] at hx
    norm_num at hx
  apply Near.all
  intro i
  apply (Near.all (fun a => Near.all (each i a))).imp
  intro x hx
  exact powers_dual hh le (T i) x (fun _ _ => hx _ _)

lemma separate (hh : 0<h) (le : h ≤ p) (T : Curve p I) (c : ℝ)
    (inj : ∀ i, Function.Injective (fun a => (T i a).eval c))
    (v : (I → Fin h) → ℝ[X]) (nz : v ≠ 0) :
    ∃ s, polyForm T v s ≠ 0 := by
  by_contra! eq
  apply nz
  funext d
  change v d = 0
  apply vanishes (c:=c)
  apply (near_dual hh le T c inj).imp
  intro x ok
  choose w hw using ok
  let M (i : I) := powers (h:=h) (T i) x
  let f (s : I → ZMod p) := ∏ i, w i (s i) (d i)
  have dot (r : I → Fin h) :
      (∑ s : I → ZMod p, f s * ∏ i, M i (s i) (r i)) = if d=r then 1 else 0 := by
    simp only [f,M,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => w i a (d i) * powers (T i) x a (r i))]
    simp only [hw]
    split
    next e => subst r; simp
    next n =>
      obtain ⟨i,t⟩ := Function.ne_iff.mp n
      exact prod_eq_zero (mem_univ i) (if_neg t)
  have total0 : ∑ s, f s * (polyForm T v s).eval x = 0 := by simp [eq]
  simp only [eval_form,form,mul_sum] at total0
  rw [sum_comm] at total0
  have each (r : I → Fin h) :
       (∑ s : I → ZMod p, f s * ((v r).eval x * ∏ i, powers (T i) x (s i) (r i))) =
         if d=r then (v r).eval x else 0 := by
    simp_rw [mul_left_comm _ ((v r).eval x),← mul_sum]
    rw [show (∑ s : I → ZMod p, f s * ∏ i, powers (T i) x (s i) (r i)) = _ from dot r]
    split <;> simp
  simpa only [each,Fintype.sum_ite_eq] using total0

#print axioms transport
#print axioms separate
end
end AJT.Weights.Path.Sector
