import Direct.PoolPeel

/-! Simultaneous prescriptions for any small set of unmarked logical bits. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Storage
set_option maxHeartbeats 1900000

variable {I J G : Type} [DecidableEq I] [DecidableEq J] [AddCommGroup G]
  {d N : ℕ} {L A : Finset J} {R : J → Finset I} {Z S : Finset I}

/-- Fill the rows by back substitution. The initial word may be arbitrary.
For Boolean outputs take the group of order two. -/
theorem fill (layout : Layout d N R L) (sub : A ⊆ L) (many : A.card ≤ N)
    (cheap : ∀ j ∈ A, 4*(R j ∩ Z).card < d) (x : I → G) (b : J → G) :
    ∃ y : I → G, (∀ i ∉ A.biUnion R \ Z, y i = x i) ∧
      ∀ j ∈ A, ∑ i ∈ R j, y i = b j := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with h | ne
    · subst A
      exact ⟨x, fun _ _ => rfl, by simp⟩
    obtain ⟨j,hj,i,ij,free,alone⟩ := pivot layout sub many ne cheap
    obtain ⟨y,stay,done⟩ := ih (A.erase j) (erase_ssubset hj)
      (Subset.trans (erase_subset _ _) sub)
      ((card_erase_lt_of_mem hj).le.trans many) (fun k hk => cheap k (mem_erase.mp hk).2)
    let z := Function.update y i (b j - ∑ v ∈ (R j).erase i, y v)
    have other (v : I) (vi : v ≠ i) : z v = y v :=
      Function.update_of_ne vi _ _
    refine ⟨z,?_,?_⟩
    · intro v outside
      have vi : v ≠ i := by
        rintro rfl
        exact outside (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,ij⟩,free⟩)
      rw [other v vi]
      apply stay
      intro inside
      obtain ⟨used,off⟩ := mem_sdiff.mp inside
      obtain ⟨r,hr,c⟩ := mem_biUnion.mp used
      exact outside (mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨r,(mem_erase.mp hr).2,c⟩,off⟩)
    intro k hk
    by_cases eq : k = j
    · subst k
      have kept : ∑ v ∈ (R j).erase i, z v = ∑ v ∈ (R j).erase i, y v :=
        sum_congr rfl fun v hv => other v (mem_erase.mp hv).1
      rw [← add_sum_erase (R j) z ij,kept]
      unfold z
      rw [Function.update_self,sub_add_cancel]
    · have mem := mem_erase.mpr ⟨eq,hk⟩
      refine Eq.trans (sum_congr rfl ?_) (done k mem)
      intro v hv
      apply other
      rintro rfl
      exact alone k mem hv

/-- Mark once, before choosing the prescribed rows, their values
or the initial physical word. -/
theorem prescribe (G : Type) [AddCommGroup G]
    (layout : Layout d N R L) (small : 8*S.card ≤ d*N) :
    ∃ B ⊆ L, d*B.card ≤ 5*S.card ∧
    ∀ A ⊆ L \ B, A.card ≤ N → ∀ (x : I → G) (b : J → G),
    ∃ y : I → G, (∀ i ∉ A.biUnion R \ locked R S B, y i = x i) ∧
      ∀ j ∈ A, ∑ i ∈ R j, y i = b j := by
  obtain ⟨sub,cost,light⟩ := close layout small
  refine ⟨_,sub,cost,?_⟩
  intro A ok many
  exact fill layout (Subset.trans ok sdiff_subset) many fun j hj => light j (ok hj)

end Direct.Storage
