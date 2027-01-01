import Monotone.EarlyScan

/-! Prefix prices for the second high scan. The witness can be
a question retained in a later branch, even if it was not asked
during the failed scan itself. -/
namespace CubeTree.PriceScan
open Finset
variable {I J : Type}

def prefixOK (d K : I → ℕ) (B : ℕ) (row : List I) :=
  ∀ before i after, row = before ++ i :: after →
    (before.map K).sum + K i ≤ B*d i

/-- A witness may occur strictly after a shorter actual scan. -/
theorem later (d K : I → ℕ) (B : ℕ) (row : List I)
    (ok : prefixOK d K B row) (used middle : List I)
    (i : I) (tail : List I) (h : row = used ++ middle ++ i :: tail) :
    (used.map K).sum ≤ B*d i ∧ K i ≤ B*d i := by
  have a := ok (used ++ middle) i tail h
  rw [List.map_append,List.sum_append] at a
  omega

theorem at_end (d K : I → ℕ) (B : ℕ) (row : List I)
    (ok : prefixOK d K B row) (used : List I)
    (i : I) (tail : List I) (h : row = used ++ i :: tail) :
    ((used ++ [i]).map K).sum ≤ B*d i ∧ K i ≤ B*d i := by
  have a := ok used i tail h
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

variable [DecidableEq I]

/-- Charge a row once, even if the lifted path offers several witnesses. -/
theorem loadBound (rows : Finset J) (Z : Finset I) (g : J → I)
    (w : I → ℕ) (fee : J → ℕ) (D B : ℕ)
    (hit : ∀ j ∈ rows, g j ∈ Z)
    (price : ∀ j ∈ rows, fee j ≤ B*w (g j))
    (occ : ∀ i ∈ Z, (rows.filter fun j => g j = i).card ≤ D) :
    ∑ j ∈ rows, fee j ≤ B*D*∑ i ∈ Z, w i := by
  have single (j : J) (hj : j ∈ rows) :
      fee j ≤ ∑ i ∈ Z, if g j = i then B*w i else 0 := by
    simpa [hit j hj] using price j hj
  calc
    _ ≤ ∑ j ∈ rows, ∑ i ∈ Z, if g j = i then B*w i else 0 := sum_le_sum single
    _ = ∑ i ∈ Z, ∑ j ∈ rows, if g j = i then B*w i else 0 := sum_comm
    _ ≤ ∑ i ∈ Z, B*D*w i := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
      exact (Nat.mul_le_mul_right (B*w i) (occ i hi)).trans_eq (by ring)
    _ = _ := by rw [mul_sum]

theorem splitBill (U P : Finset I) (aff : I → Prop) [DecidablePred aff]
    (w : I → ℕ) (r : ℕ) (sub : P ⊆ U)
    (all : ∑ i ∈ U, w i ≤ r) :
    ∑ i ∈ U.filter aff, w i ≤
      (r - ∑ i ∈ P, w i) + ∑ i ∈ P.filter aff, w i := by
  have small : ∑ i ∈ U.filter aff \ P.filter aff, w i ≤ ∑ i ∈ U \ P, w i := by
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨u,s⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨u,fun p => b (mem_filter.mpr ⟨p,s⟩)⟩
  have h : P.filter aff ⊆ U.filter aff := by
    intro i hi
    obtain ⟨p,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub p,a⟩
  have e := sum_sdiff h (f := w)
  have f := sum_sdiff sub (f := w)
  omega

/-- Discarded weights are paid in the rank gap. A witness in the
retained set has already passed the individual affordability check. -/
theorem charge (A : Finset J) (U P : Finset I) (K w : I → ℕ)
    (g : J → I) (fee : J → ℕ) (D B r : ℕ)
    (hit : ∀ j ∈ A, g j ∈ U)
    (ok : ∀ j ∈ A, fee j ≤ B*w (g j) ∧ K (g j) ≤ B*w (g j))
    (occ : ∀ i ∈ U, (A.filter fun j => g j = i).card ≤ D)
    (sub : P ⊆ U) (all : ∑ i ∈ U, w i ≤ r) :
    ∑ j ∈ A, fee j ≤ B*D*((r - ∑ i ∈ P, w i) +
        ∑ i ∈ P.filter (fun i => K i ≤ B*w i), w i) := by
  let aff := fun i => K i ≤ B*w i
  have good : ∀ j ∈ A, g j ∈ U.filter aff :=
    fun j h => mem_filter.mpr ⟨hit j h,(ok j h).2⟩
  exact (loadBound A (U.filter aff) g w fee D B good (fun j h => (ok j h).1)
    (fun i h => occ i (mem_filter.mp h).1)).trans
    (Nat.mul_le_mul_left _ (splitBill U P aff w r sub all))

theorem saving {s w K : ℚ} (large : 32 ≤ s) (pos : 1 ≤ w)
    (small : K ≤ 32*w) : K ≤ 16*s*w-4*s-10*s*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr pos)]

theorem enough {s W T q k Z F M : ℚ} (large : 8*T ≤ s) (pos : 1 ≤ T)
    (room : 1 ≤ q) (probes : 1 ≤ k) (shared : 1 ≤ Z)
    (game : F ≤ 16*s*W-4*s*k-10*s*Z) (before : M ≤ T*(q+k+Z)) :
    F+M+4 ≤ GuardFee.target s (W+q) 0 := by
  unfold GuardFee.target
  have a := mul_nonneg (show 0 ≤ 16*s-T by linarith) (sub_nonneg.mpr room)
  have b := mul_nonneg (show 0 ≤ 4*s-T by linarith) (sub_nonneg.mpr probes)
  have c := mul_nonneg (show 0 ≤ 10*s-T by linarith) (sub_nonneg.mpr shared)
  linarith

end CubeTree.PriceScan
