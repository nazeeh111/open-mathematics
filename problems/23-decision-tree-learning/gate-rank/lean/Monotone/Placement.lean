import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A fixed center cannot usually put prescribed zeros and ones in a
uniformly permuted set of marked positions. The center may be sampled
from any distribution independent of the permutation. -/
namespace CubeTree.Placement
open Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def hits (z : I → Bool) (e : J ↪ I) (B : Finset J) : Finset (Equiv.Perm I) :=
  univ.filter fun p => ∀ j, z (p (e j)) = false ↔ j ∈ B

theorem placement (z : I → Bool) (e : J ↪ I) (B : Finset J) :
    (hits z e B).card * Nat.choose (Fintype.card J) B.card ≤ Fintype.card (Equiv.Perm I) := by
  let marks := powersetCard B.card (univ : Finset J)
  let move : Finset J → Equiv.Perm J := fun A =>
    if h : A.card = B.card then
      Equiv.extendSubtype (p:=fun j => j ∈ A) (q:=fun j => j ∈ B)
        (Finset.equivOfCardEq h)
    else Equiv.refl J
  have act (A : Finset J) (h : A ∈ marks) (j : J) : move A j ∈ B ↔ j ∈ A := by
    have size := (mem_powersetCard.mp h).2
    simp only [move,dif_pos size]
    let t := Finset.equivOfCardEq size
    constructor
    · intro yes
      by_contra no
      exact (Equiv.extendSubtype_not_mem (p:=fun x => x ∈ A) (q:=fun x => x ∈ B) t j no) yes
    · exact Equiv.extendSubtype_mem (p:=fun x => x ∈ A) (q:=fun x => x ∈ B) t j
  let code := fun a : Equiv.Perm I × Finset J =>
    ((move a.2).viaFintypeEmbedding e).trans a.1
  have read (p : Equiv.Perm I) (A : Finset J)
      (hp : (p,A) ∈ hits z e B ×ˢ marks) (j : J) :
      z (code (p,A) (e j)) = false ↔ j ∈ A := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    simp only [code,Equiv.trans_apply,Equiv.Perm.viaFintypeEmbedding_apply_image]
    exact ((mem_filter.mp ha).2 _).trans (act A hb j)
  have cnt : (hits z e B ×ˢ marks).card ≤ (univ : Finset (Equiv.Perm I)).card := by
    refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
    rintro ⟨p,A⟩ h ⟨q,C⟩ k eq
    have same : A = C := by
      ext j
      rw [←read p A h j, ←read q C k j,eq]
    subst C
    have : p = q := by
      ext i
      obtain ⟨j,rfl⟩ := ((move A).viaFintypeEmbedding e).surjective i
      exact congrArg (fun a : Equiv.Perm I => a j) eq
    exact Prod.ext this rfl
  simpa only [marks,card_product,card_powersetCard,card_univ] using cnt

/-- A catalogue index can include the candidate mask and selected
guard positions. The seed and index do not depend on the permutation. -/
theorem catalogue {C Z : Type} [Fintype C] [Fintype Z]
    (center : C → Z → I → Bool) (e : C → J ↪ I) (B : Finset J)
    (bad : Finset (Equiv.Perm I)) (t : ℕ)
    (detected : ∀ p ∈ bad, t ≤
        ∑ c, ∑ u, if p ∈ hits (center c u) (e c) B then 1 else 0) :
    bad.card * t * Nat.choose (Fintype.card J) B.card ≤
      Fintype.card C * (Fintype.card Z * Fintype.card (Equiv.Perm I)) := by
  let obs := fun p c u => if p ∈ hits (center c u) (e c) B then 1 else (0 : ℕ)
  have total : bad.card * t ≤ ∑ c, ∑ u, (hits (center c u) (e c) B).card := by
    calc
      _ = ∑ _ ∈ bad, t := by simp
      _ ≤ ∑ p ∈ bad, ∑ c, ∑ u, obs p c u := sum_le_sum detected
      _ ≤ ∑ p, ∑ c, ∑ u, obs p c u :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        simp [obs]
  refine (Nat.mul_le_mul_right _ total).trans ?_
  have each (c : C) : (∑ u, (hits (center c u) (e c) B).card) *
      Nat.choose (Fintype.card J) B.card ≤
      Fintype.card Z * Fintype.card (Equiv.Perm I) := by
    rw [sum_mul]
    simpa using (sum_le_sum (s := (univ : Finset Z))
      (fun u _ => placement (center c u) (e c) B))
  rw [sum_mul]
  simpa using (sum_le_sum (s := (univ : Finset C)) (fun c _ => each c))

end CubeTree.Placement
