import Direct.CompareDistinct

/-! A family of individually rare errors cannot erase too many samples. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type}

def misses (E : Finset (Input I)) (p : I × Bool) :=
  E.filter fun x => x p.1 ≠ p.2

def kept (E : Finset (Input I)) (A : Pattern I) :=
  E \ A.biUnion (misses E)

theorem all_kept {E : Finset (Input I)} {A : Pattern I} {x : Input I}
    (h : x ∈ kept E A) : matchesPins A x := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  intro i b mem
  by_contra wrong
  exact v (mem_biUnion.mpr ⟨(i,b),mem,mem_filter.mpr ⟨u,wrong⟩⟩)

theorem survive {E : Finset (Input I)} {A : Pattern I} {h M : ℕ}
    (charge : ∀ p ∈ A, (misses E p).card ≤ h) (large : M + A.card * h ≤ E.card) :
    M ≤ (kept E A).card := by
  have n : A.biUnion (misses E) ⊆ E := by
    intro x hx
    obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have bound : (A.biUnion (misses E)).card ≤ A.card*h := by
    refine card_biUnion_le.trans ?_
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum charge
  have e : (kept E A).card + (A.biUnion (misses E)).card = E.card :=
    card_sdiff_add_card_eq_card n
  omega

variable [DecidableEq I] [Fintype I]

theorem count_pins {E : Finset (Input I)} {A : Pattern I} {M : ℕ}
    (many : M ≤ (kept E A).card) : M * 2^A.card ≤ 2^(Fintype.card I) := by
  by_cases h : M = 0
  · simp [h]
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero h) many)
  let J := A.image Prod.fst
  have size : J.card = A.card := by
    apply card_image_of_injOn
    intro p u q v eq
    have px : a p.1 = p.2 := all_kept ha _ _ u
    have qx : a q.1 = q.2 := all_kept ha _ _ v
    exact Prod.ext eq (px.symm.trans ((congrArg a eq).trans qx))
  have same : ∀ x ∈ kept E A, Agrees J x a := by
    intro x hx i hi
    obtain ⟨p,u,rfl⟩ := mem_image.mp hi
    exact (all_kept hx _ _ u).trans (all_kept ha _ _ u).symm
  have u := pinned_bound (kept E A) J a same
  rw [size] at u
  have p := (Nat.mul_le_mul_right (2^A.card) many).trans u
  simpa only [Input,Fintype.card_fun,Fintype.card_bool] using p

end Direct.Compare
