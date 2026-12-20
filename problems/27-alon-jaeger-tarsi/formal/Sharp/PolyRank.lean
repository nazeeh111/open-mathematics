import Generic.LocalPaths

/-!
# Counting independent columns with polynomial entries

The proof works over the reals by sampling. The number of samples
can be chosen arbitrarily large compared to the degrees of the matrix.
-/

namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section

lemma vanishes {c : ℝ} (f : ℝ[X]) (near : Near c (fun x => f.eval x = 0)) :
    f = 0 := by
  obtain ⟨x,inj,zero⟩ := near.pick (f.natDegree+1)
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj zero
    (by rw [Fintype.card_fin]; omega)

lemma polynomial_rank {S T : Type} [Fintype S] [Fintype T]
    (M : S → T → ℝ[X])
    (null : ∀ v : T → ℝ[X], (∀ s, ∑ t, v t * M s t = 0) → v = 0) :
    Fintype.card T ≤ Fintype.card S := by
  classical
  let N := univ.sup (fun s => univ.sup (fun t => (M s t).natDegree))
  let r := (N+1) * Fintype.card S + 1
  let P (f : T → Fin r → ℝ) (s : S) := ∑ t, interp (f t) * M s t
  have deg (f : T → Fin r → ℝ) (s : S) : (P f s).natDegree < r+N+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro t _
    have le := degree_interp (f t)
    rw [Fintype.card_fin] at le
    apply natDegree_mul_le.trans
    apply Nat.add_le_add le
    exact (le_sup (f:=fun j => (M s j).natDegree) (mem_univ t)).trans
      (le_sup (f:=fun i => univ.sup (fun j => (M i j).natDegree)) (mem_univ s))
  let F : (T → Fin r → ℝ) →ₗ[ℝ] (S → Fin (r+N+1) → ℝ) :=
    { toFun := fun f s i => (P f s).eval (node i)
      map_add' := by
        intro f g
        funext s i
        simp [P,interp,eval_finset_sum,add_mul,sum_add_distrib]
      map_smul' := by
        intro a f
        funext s i
        simp [P,interp,eval_finset_sum,mul_assoc,mul_sum,sum_mul] }
  have ker (f) (zero : F f = 0) : f = 0 := by
    have hp (s : S) : P f s = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (inj_node (Fin (r+N+1)))
      · intro i
        exact congrFun (congrFun zero s) i
      rw [Fintype.card_fin]
      exact deg f s
    have out := null (fun t => interp (f t)) hp
    funext t i
    have m : interp (f t) = 0 := congrFun out t
    rw [← interp_at (f t) i,m,eval_zero]
    rfl
  have inj : Function.Injective F := by
    intro f g h
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,h,sub_self]))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi_fintype,Module.finrank_pi,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,Module.finrank_self,mul_one] at bound
  apply le_of_not_gt
  intro big
  have a : (Fintype.card S + 1)*r ≤ Fintype.card T*r := Nat.mul_le_mul_right _ big
  have b : r = (N+1)*Fintype.card S+1 := rfl
  nlinarith only [a,b,bound]

#print axioms polynomial_rank
end
end AJT.Weights.Path.Sector
