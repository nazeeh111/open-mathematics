import Direct.SixResults

open Finset Direct.Six
namespace CheckSix

theorem unbiased :
    Monotone gate ∧ Partition cells ∧ witness.valid ∅ univ = true ∧
    cost (1/2) cells = 33/8 ∧
    cost (1/2) (witness.parts ∅ univ) = 67/16 ∧
    (∀ L, Partition L → 33/8 ≤ cost (1/2) L) ∧
    (∀ t : Tree, t.valid ∅ univ = true → 67/16 ≤ cost (1/2) (t.parts ∅ univ)) :=
  ⟨increasing,partition,valid_tree,uniform⟩

theorem biased (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    (∀ L, Partition L → cost p cells ≤ cost p L) ∧
    (∀ t : Tree, t.valid ∅ univ = true →
      cost p (witness.parts ∅ univ) ≤ cost p (t.parts ∅ univ)) ∧
    cost p cells = 3 + 3*(p*(1-p)) + 6*(p*(1-p))^2 ∧
    cost p (witness.parts ∅ univ) - cost p cells = (p*(1-p))^2 := by
  obtain ⟨_,_,_,a,b,c,d⟩ := optima hp hq
  refine ⟨c,d,a,?_⟩
  rw [b,a,add_sub_cancel_left]

theorem strict (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (t : Tree) (ok : t.valid ∅ univ = true) :
    cost p cells < cost p (t.parts ∅ univ) :=
  separation hp hq t ok

end CheckSix
#print axioms CheckSix.unbiased
#print axioms CheckSix.biased
#print axioms CheckSix.strict
