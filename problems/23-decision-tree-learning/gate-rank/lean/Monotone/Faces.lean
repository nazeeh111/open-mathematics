import Monotone.Reset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Distribution over faces, measured with integer multiplicities.
Totals here still include the factor equal to the size of the input cube. -/
namespace CubeTree.Faces
open Finset Reset

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]

structure Face (I : Type) where
  fixed : Finset I
  value : I → Bool

def overwrite (z : Face I) (x : I → Bool) (i : I) :=
  if i ∈ z.fixed then z.value i else x i

omit [Fintype I] in
theorem restriction (t : Tree I) (f : Rule I) (h : ∀ x, t.eval x = f x) (z : Face I) :
    ∃ u : Tree I, u.leaves ≤ t.leaves ∧ ∀ x, u.eval x = f (overwrite z x) := by
  rcases z with ⟨A,b⟩
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨t,le_rfl,fun x => ?_⟩
    simpa [overwrite,funext_iff] using h x
  | @insert i A hi ih =>
    obtain ⟨u,s,hu⟩ := ih
    refine ⟨u.pin i (b i),(pin_smaller u i (b i)).trans s,fun x => ?_⟩
    have e := congrFun (eval_forced u i (b i)) x
    change (u.pin i (b i)).eval x = u.eval (Function.update x i (b i)) at e
    rw [e,hu]
    apply congrArg f
    funext j
    by_cases hij : j = i
    · subst j; simp [overwrite,hi]
    · simp [overwrite,hij,Function.update_of_ne hij]

noncomputable def raw (f : Rule I) (z : Face I) (S : Finset I) : ℕ :=
  if Disjoint S z.fixed then Tree.necessary (fun x => f (overwrite z x)) S else 0

theorem anti (t : Tree I) (f : Rule I) (ok : ∀ x, t.eval x = f x)
    (z : Face I) {S R : Finset I} (sub : S ⊆ R) :
    raw f z R ≤ raw f z S := by
  obtain ⟨u,_,h⟩ := restriction t f ok z
  unfold raw
  by_cases hr : Disjoint R z.fixed
  · rw [if_pos hr,if_pos (hr.mono_left sub)]
    exact u.necessary_anti _ h sub
  · rw [if_neg hr]; exact Nat.zero_le _

theorem single (t : Tree I) (f : Rule I) (ok : ∀ x, t.eval x = f x)
    (z : Face I) :
    (∑ S : Finset I, raw f z S) ≤ t.leaves * Fintype.card (I → Bool) := by
  obtain ⟨u,s,h⟩ := restriction t f ok z
  refine le_trans ?_ ((u.necessary_total _ h).trans (Nat.mul_le_mul_right _ s))
  refine sum_le_sum fun S _ => ?_
  unfold raw
  split
  · exact le_rfl
  · exact Nat.zero_le _

noncomputable def batch (f : Rule I) (w : J → ℕ) (z : J → Face I) (S : Finset I) :=
  ∑ j, w j * raw f (z j) S

theorem total (t : Tree I) (f : Rule I) (ok : ∀ x, t.eval x = f x)
    (w : J → ℕ) (z : J → Face I) :
    (∑ S : Finset I, batch f w z S) ≤
      (∑ j, w j) * (t.leaves * Fintype.card (I → Bool)) := by
  unfold batch
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (single t f ok _)

theorem cutoff (t : Tree I) (f : Rule I) (ok : ∀ x, t.eval x = f x)
    (w : J → ℕ) (z : J → Face I) (pool : Finset (Finset I)) (a : ℕ)
    (large : ∀ S ∈ pool, a ≤ batch f w z S) :
    pool.card * a ≤ (∑ j, w j) * (t.leaves * Fintype.card (I → Bool)) := by
  calc
    _ = ∑ _ ∈ pool, a := by simp
    _ ≤ ∑ S ∈ pool, batch f w z S := sum_le_sum large
    _ ≤ ∑ S : Finset I, batch f w z S :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := total t f ok w z

theorem width (t : Tree I) (f : Rule I) (ok : ∀ x, t.eval x = f x)
    (w : J → ℕ) (z : J → Face I) (S : Finset I) :
    2^S.card * batch f w z S ≤
      (∑ j, w j) * (t.leaves * Fintype.card (I → Bool)) := by
  rw [←card_powerset]
  apply cutoff t f ok w z
  intro R hr
  exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (anti t f ok _ (mem_powerset.mp hr)))

end CubeTree.Faces
