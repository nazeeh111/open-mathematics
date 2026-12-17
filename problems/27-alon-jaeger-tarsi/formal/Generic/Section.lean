import Generic.Sampling

/-!
# Polynomial solutions through regular points

The elimination step subtracts a multiple of a pivot vector and clears
the denominator. Its effect on the prescribed constant values is trivial.
-/

noncomputable section
namespace AJT.Weights.Path
open Polynomial Finset

variable {A R : Type} [Fintype A]

def act (M : R → A → ℝ[X]) (v : A → ℝ[X]) (i : R) := ∑ a, M i a * v a

def atPoint (M : R → A → ℝ[X]) (c : ℝ) (x : A → ℝ) (i : R) :=
  ∑ a, (M i a).eval c * x a

def FullRows (M : R → A → ℝ) : Prop :=
  ∀ y : R → ℝ, ∃ x : A → ℝ, ∀ i, ∑ a, M i a * x a = y i

private lemma reduce_row (M : R → A → ℝ[X]) (v w : A → ℝ[X]) (i j : R) :
    act M (fun a => act M w j * v a - act M v j * w a) i =
      act M w j * act M v i - act M v j * act M w i := by
  simp only [act,mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · apply Fintype.sum_congr
    intro a
    ring
  apply Fintype.sum_congr
  intro a
  ring

private lemma at_eq (M : R → A → ℝ[X]) (c : ℝ) (v : A → ℝ[X]) (x : A → ℝ)
    (hv : ∀ a, (v a).eval c = x a) (i : R) :
    (act M v i).eval c = atPoint M c x i := by
  simp only [act,atPoint,eval_finset_sum,eval_mul,hv]

theorem through [Fintype R] (M : R → A → ℝ[X]) (c : ℝ)
    (reg : FullRows (fun i a => (M i a).eval c)) (x : A → ℝ)
    (sol : ∀ i, atPoint M c x i = 0) :
    ∃ v : A → ℝ[X], (∀ a, (v a).eval c = x a) ∧ ∀ i, act M v i = 0 := by
  classical
  have solve (S : Finset R) (z : A → ℝ) (hz : ∀ i ∈ S, atPoint M c z i = 0) :
      ∃ v : A → ℝ[X], (∀ a, (v a).eval c = z a) ∧ ∀ i ∈ S, act M v i = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty => exact ⟨fun a => Polynomial.C (z a),by simp,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨w0,h0⟩ := reg (fun i => if i=j then 1 else 0)
      obtain ⟨w,ew,sw⟩ := ih w0 (fun i hi =>
        (h0 i).trans (if_neg (show i ≠ j from fun e => hj (e ▸ hi))))
      obtain ⟨v,ev,sv⟩ := ih z (fun i hi => hz i (mem_insert_of_mem hi))
      have u : (act M w j).eval c = 1 :=
        (at_eq M c w w0 ew j).trans ((h0 j).trans (if_pos rfl))
      have t : (act M v j).eval c = 0 :=
        (at_eq M c v z ev j).trans (hz j (mem_insert_self _ _))
      refine ⟨fun a => act M w j * v a - act M v j * w a, ?_, ?_⟩
      · intro a
        simp only [eval_sub,eval_mul,u,t,ev,one_mul,zero_mul,sub_zero]
      intro i hi
      rw [reduce_row]
      rcases mem_insert.mp hi with e|e
      · subst i
        ring
      simp [sv i e,sw i e]
  obtain ⟨v,e,h⟩ := solve univ x (fun i _ => sol i)
  exact ⟨v,e,fun i => h i (mem_univ _)⟩

#print axioms through
end AJT.Weights.Path
