import Direct.FirstMoments

/-! Interpolation on selected points from signed first-match regions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

variable {U : Type} [Fintype U] {n d m : ℕ}
variable {x : U → Point n} {w : U → R}

/-- A mixed term, evaluated only on the supplied sample. -/
def test (P N X : Point n) := P ⊆ X ∧ Disjoint N X

/-- The first-match specification is relative to the supplied sample.
The sample may omit arbitrary points. Rules may be unused. -/
structure Order (x : U → Point n) (d : ℕ) where
  pos : ℕ → Point n
  neg : ℕ → Point n
  rule : U → ℕ
  width : ∀ i, (pos i).card + (neg i).card ≤ d
  success : ∀ u, test (pos (rule u)) (neg (rule u)) (x u)
  first : ∀ u i, test (pos i) (neg i) (x u) → rule u ≤ i

open scoped BigOperators

/-- Positive moments of degree d also annihilate all signed tests of
width at most d. This holds without a consistency assumption. -/
theorem signed_zero {h : ℕ}
    (pos : ∀ Q : Point n, Q.card ≤ d → mom x w h Q = 0)
    (P N : Point n) (short : P.card + N.card ≤ d) :
    (∑ u, if test P N (x u) then w u * tag (x u) ^ h else 0) = 0 := by
  induction N using Finset.induction_on generalizing P with
  | empty => simpa [test, mom] using pos P (by simpa using short)
  | @insert i N hi ih =>
    rw [card_insert_of_not_mem hi] at short
    have a := ih P (by omega)
    have b := ih (insert i P) (by have := card_insert_le i P; omega)
    have z := congrArg₂ (fun v w : R => v-w) a b
    simp only [sub_self,← sum_sub_distrib] at z
    refine Eq.trans ?_ z
    apply sum_congr rfl
    intro u _
    by_cases hit : i ∈ x u
    · by_cases s : P ⊆ x u ∧ Disjoint N (x u) <;>
        simp [test, disjoint_insert_left, insert_subset_iff, hit, s]
    · simp [test, disjoint_insert_left, insert_subset_iff, hit]

omit [Fintype U] in
/-- A vector on a small set is recovered from as many ordinary power
moments as the size of the set. -/
theorem powers_zero {S : Finset U} (cap : S.card ≤ m)
    (distinct : Function.Injective x)
    (all : ∀ h < m, (∑ u ∈ S, w u * tag (x u) ^ h) = 0) :
    ∀ u ∈ S, w u = 0 := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin S.card → R := fun j => tag (x (e j).val)
  let v : Fin S.card → R := fun j => w (e j).val
  have inj : Function.Injective f := by
    intro a b h
    exact e.injective (Subtype.ext (distinct (tag_injective h)))
  have kill : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro i
    rw [← all i.val (i.isLt.trans_le cap), ← sum_coe_sort S]
    exact Fintype.sum_equiv e (fun j => v j * f j ^ i.val)
      (fun u : ↥S => w u.val * tag (x u.val) ^ i.val) (fun _ => rfl)
  intro u hu
  obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
  have here := congrFun kill j
  simpa [v,hj] using here

def region (o : Order x d) (i : ℕ) : Finset U := univ.filter (fun u => o.rule u = i)

@[simp] theorem mem_region {o : Order x d} {i : ℕ} {u : U} :
    u ∈ region o i ↔ o.rule u = i := by simp [region]

/-- Triangular recovery, earliest rule first. -/
theorem identify (distinct : Function.Injective x) (o : Order x d)
    (cap : ∀ i, (region o i).card ≤ m)
    (all : ∀ h < m, ∀ Q : Point n, Q.card ≤ d → mom x w h Q = 0) : w = 0 := by
  suffices claim : ∀ i, ∀ u ∈ region o i, w u = 0 by
    funext u
    exact claim (o.rule u) u (mem_region.mpr rfl)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply powers_zero (cap i) distinct
    intro j hj
    have eq := signed_zero (all j hj) (o.pos i) (o.neg i) (o.width i)
    rw [← eq, region,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases here : o.rule u = i
    · have hit := o.success u
      rw [here] at hit
      rw [if_pos here,if_pos hit]
    · rw [if_neg here]
      split
      next ht =>
        have prev := o.first u i ht
        rw [ih (o.rule u) (lt_of_le_of_ne prev here) u (mem_region.mpr rfl),zero_mul]
      next => rfl

end Direct.First
