import Direct.FairScale

/-!
For every exponent and every fixed positive advantage there is a
neighborhood of 1/2 in which a single family defeats the power bound.
All quantifiers on the number of edge positions are explicit. No
asymptotic choice of codes, cells or error estimates is a premise.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Width Direct.Read
noncomputable section
namespace Direct.RowPair
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8000

/-- Statements at one dimension, with both kinds of decision tree
spelled out. The graph trees read edge bits. The requested ordinary
trees read uniformly distributed input bits. -/
def Gap (j k r N q A a : ℕ) : Prop :=
  Fintype.card (Domain j k r) ≤ N ∧
  (∀ x, ∃ Q : UniformBarrier.Tree (Fin N), height Q ≤ q ∧
    ∀ y, Q.run y = target j k r N y x) ∧
  (∀ y, ∀ x : Input (Coord j k r),
    target j k r N y (Option.elim · false x) ≠
    target j k r N y (Option.elim · true x)) ∧
  (∀ y : Input (Fin N), (∃ i, y i = true) →
    ∃ T : DTree (Domain j k r), T.leaves ≤ 2*N ∧
    ∀ x, T.run x = target j k r N y x) ∧
  ∀ T : DTree (Domain j k r),
    2*A*miss (target j k r N (fun _ => false)) T +
      Fintype.card (Input (Domain j k r)) ≤ A * Fintype.card (Input (Domain j k r)) →
    (2*N)^a < T.leaves

theorem assemble {j k r N q A a : ℕ} (hk : 0 < k) (hr : 0 < r)
    (scale : 88*A*a ≤ j) (deep : 5^(j+1) ≤ width j k)
    (low : 2^(5*r*width j k) ≤ N) (high : N < 2^(10*r*width j k))
    (budget : 2 * count j k * N ≤ 4 * count j k * q + N) :
    Gap j k r N q A a := by
  obtain ⟨large,sz⟩ := words_fit hk hr low
  refine ⟨sz,?_,signed_value _ _ _ _,linear j k r N deep low,
    fun T => impossible hk hr scale high T⟩
  intro x
  obtain ⟨Q,h,eq⟩ := probe j k r N large x
  have p : 0 < 4 * count j k := Nat.mul_pos (by decide) (positive j k)
  exact ⟨Q,Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (h.trans budget)) p,eq⟩

/-- The level and verification width are chosen before the number
of positions and the budget. This uses more copies than necessary
for the sharp quantitative estimate in the paper. -/
theorem all_powers (A a : ℕ) :
    ∃ j k L : ℕ, 0 < k ∧ 2 ≤ count j k ∧ 2*count j k ≤ L ∧
      ∀ N q : ℕ, L ≤ N → 2 * count j k * N ≤ 4 * count j k * q + N →
        ∃ r : ℕ, 0 < r ∧ Gap j k r N q A a := by
  let j := 88*A*a
  let k := 5^(j+1)
  have hk : 0 < k := pow_pos (by decide) _
  have deep : 5^(j+1) ≤ width j k := by
    have t : 0 < 4^(j+1) := pow_pos (by decide) _
    change k ≤ k*4^(j+1)
    simpa using Nat.mul_le_mul_left k t
  have hw : 0 < width j k := lt_of_lt_of_le hk deep
  have pos : 2 ≤ count j k := by
    simpa [count] using Nat.pow_le_pow_right (by decide : 0 < 2) hw
  refine ⟨j,k,2^(5*width j k),hk,pos,?_,?_⟩
  · rw [count,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro N q lo budget
  obtain ⟨r,hr,y,z⟩ := choose_repeat hw lo
  exact ⟨r,hr,assemble hk hr (show 88*A*a ≤ j from le_rfl) deep y z budget⟩

theorem midpoint (A a : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ j k r : ℕ,
      0 < k ∧ 0 < r ∧ Gap j k r N (N/2) A a := by
  obtain ⟨j,k,L,hk,_,fit,uniform⟩ := all_powers A a
  refine ⟨L,?_⟩
  intro N hN
  have h := Nat.mul_le_mul_left (2*count j k) (show N ≤ 2*(N/2)+1 by omega)
  have t : 2*count j k*N ≤ 4*count j k*(N/2)+N := by
    linarith only [h,fit,hN]
  obtain ⟨r,hr,b⟩ := uniform N (N/2) hN t
  exact ⟨j,k,r,hk,hr,b⟩

end Direct.RowPair
