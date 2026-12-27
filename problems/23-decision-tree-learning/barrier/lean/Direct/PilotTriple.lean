import Direct.PilotWidth

/-! Both branching rules for an arbitrary residual support bound. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Pilot
set_option maxHeartbeats 560000

variable {I : Type} [DecidableEq I] {P C S : Finset I} {N : I → Finset I}
  {f : (I → Bool) → Bool} {k : ℕ}

theorem one_row (e : ∀ i ∈ S, P ∩ N i = {i}) :
    conflicts S (fun _ => P) N = S := by
  apply Subset.antisymm _ (self_conflict e)
  intro j hj
  obtain ⟨a,b⟩ := mem_inter.mp hj
  obtain ⟨_,_,p⟩ := mem_biUnion.mp a
  obtain ⟨i,h,n⟩ := mem_biUnion.mp b
  have r : j ∈ P ∩ N i := mem_inter.mpr ⟨p,n⟩
  rw [e i h,mem_singleton] at r
  exact r.symm ▸ h

/-- A trial has to hit the specified subset of a positive row.
The negative case reverses the orientation of the cube. -/
theorem large_row (ok : permits f C k) (many : k < S.card)
    (p : Obs f true P) (n : ∀ i ∈ S, Obs f false (N i))
    (e : ∀ i ∈ S, P ∩ N i = {i}) :
    ∃ i ∈ S, i ∈ C := by
  have h := must_hit ok many (fun _ _ => p) n e
  rw [one_row e] at h
  exact h

theorem bounded_branch {U : Finset I} {A B : I → Finset I}
    (ok : permits f C k) (count : S.card = k+1)
    (p : ∀ i ∈ S, Obs f true (A i)) (n : ∀ i ∈ S, Obs f false (B i))
    (e : ∀ i ∈ S, A i ∩ B i = {i}) (z : I → Bool)
    (a : ∀ i ∈ S, ∀ j ∈ A i, j ∈ U → z j = true)
    (b : ∀ i ∈ S, ∀ j ∈ B i, j ∈ U → z j = false)
    (small : ∀ i ∈ S, (A i \ U).card ≤ k) :
    (conflicts S A B).card ≤ (k+1)*k ∧
      ∃ i ∈ conflicts S A B, i ∈ C \ U := by
  have d := outside z a b
  have w := width d small
  rw [count] at w
  obtain ⟨i,h,m⟩ := must_hit ok (show k < S.card by omega) p n e
  exact ⟨w,i,h,mem_sdiff.mpr ⟨m,fun u => disjoint_left.mp d u h⟩⟩

end Direct.Pilot
