import Direct.OverlapCoins

/-! A geometric isolation bound from counting one extra forbidden block
at a time. The optimizing coefficient is kept in integer form. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes
open scoped Classical
noncomputable section
namespace Direct.Overlap

set_option maxHeartbeats 1600000

variable {U : Type} [Fintype U] [DecidableEq U] {i j : U} {q : ℕ} {R : Finset U}

def retained (q : ℕ) (i : U) (R : Finset U) :=
  univ.filter fun c : U → Fin q => solo c i R

theorem collision_step (ne : j ≠ i) (fresh : j ∉ R) :
    ((retained q i R).filter fun c => c j = c i).card * q ≤ (retained q i R).card := by
  let A := (retained q i R).filter fun c => c j = c i
  have ok (z : A × Fin q) : Function.update z.1.val j z.2 ∈ retained q i R := by
    have e : solo z.1.val i R := (mem_filter.mp (mem_filter.mp z.1.property).1).2
    refine mem_filter.mpr ⟨mem_univ _,fun u hu => ?_⟩
    have u_ne : u ≠ j := by rintro rfl; contradiction
    simpa only [Function.update_of_ne u_ne,Function.update_of_ne ne.symm] using e u hu
  let put : A × Fin q → retained q i R := fun z =>
    ⟨Function.update z.1.val j z.2,ok z⟩
  have inj : Function.Injective put := by
    rintro ⟨⟨c,hc⟩,a⟩ ⟨⟨d,hd⟩,b⟩ eq
    have f : Function.update c j a = Function.update d j b := congrArg Subtype.val eq
    have same : ∀ k ≠ j, c k = d k := by
      intro k nk
      simpa [Function.update,nk] using congrFun f k
    have tab : c = d := by
      funext k
      by_cases h : k = j
      · subst k
        exact (mem_filter.mp hc).2.trans ((same i ne.symm).trans (mem_filter.mp hd).2.symm)
      exact same k h
    have ab : a = b := by simpa using congrFun f j
    subst d b
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,A] using
    Fintype.card_le_of_injective put inj

theorem next_color (k : ℕ) (ne : j ≠ i) (fresh : j ∉ R) :
    (retained (k+1) i R).card * k ≤ (retained (k+1) i (insert j R)).card * (k+1) := by
  let C := retained (k+1) i R
  have e : C.filter (fun c => ¬c j = c i) = retained (k+1) i (insert j R) := by
    ext c
    simp only [C,retained,mem_filter,solo,forall_mem_insert,ne_eq]
    tauto
  have h := filter_card_add_filter_neg_card_eq_card (s := C) (fun c => c j = c i)
  rw [e] at h
  have b : (C.filter fun c => c j = c i).card * (k+1) ≤ C.card :=
    collision_step ne fresh
  have add := congrArg (fun n : ℕ => n*(k+1)) h
  dsimp only at add
  rw [add_mul,Nat.mul_succ C.card] at add
  change C.card*k ≤ _
  omega

theorem isolate (k : ℕ) (outside : i ∉ R) :
    Fintype.card (U → Fin (k+1)) * k^R.card ≤
      (retained (k+1) i R).card * (k+1)^R.card := by
  induction R using Finset.induction_on with
  | empty => simp [retained,solo]
  | @insert j R fresh ih =>
    have ne : j ≠ i := by rintro rfl; simp at outside
    have o : i ∉ R := fun h => outside (mem_insert_of_mem h)
    rw [card_insert_of_not_mem fresh,pow_succ,pow_succ (k+1),← mul_assoc]
    refine (Nat.mul_le_mul_right k (ih o)).trans ?_
    rw [mul_right_comm,← mul_assoc,mul_right_comm _ _ (k+1)]
    exact Nat.mul_le_mul_right _ (next_color k ne fresh)

/-- Compare adjacent terms without taking logarithms or dividing.
At a tie either neighboring index may be used. -/
def numerator (w k j : ℕ) := (w-j)*(k+1)^j*k^(w-j)

theorem adjacent (w k j : ℕ) (h : j < w) :
    let r := w-j
    ∃ M, numerator w k j = r*k*M ∧ numerator w k (j+1) = (r-1)*(k+1)*M := by
  refine ⟨(k+1)^j*k^(w-(j+1)),?_,?_⟩
  · dsimp only [numerator]
    have e : k^(w-j) = k^(w-(j+1))*k := by
      rw [← pow_succ,show w-(j+1)+1=w-j by omega]
    rw [e]
    ring
  · dsimp only [numerator]
    rw [show w-j-1=w-(j+1) by omega,pow_succ]
    ring

theorem peak (w k j : ℕ) (half : k = w/2) (le : j ≤ w) :
    numerator w k j ≤ numerator w k k := by
  by_cases left : j ≤ k
  · have chain : ∀ a : ℕ, j ≤ a → a ≤ k → numerator w k j ≤ numerator w k a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ a _ ih =>
        intro top
        obtain ⟨M,e,f⟩ := adjacent w k a (by omega)
        refine (ih (by omega)).trans ?_
        rw [e,f]
        refine Nat.mul_le_mul_right _ ?_
        have div : w-a = (w-a-1)+1 := by omega
        rw [Nat.mul_succ (w-a-1) k,show (w-a)*k = (w-a-1)*k+k by
          exact (congrArg (fun z => z*k) div).trans (Nat.succ_mul _ _)]
        omega
    exact chain k left le_rfl
  have right : k ≤ j := by omega
  clear left
  induction j, right using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    obtain ⟨M,e,f⟩ := adjacent w k j (by omega)
    refine le_trans ?_ (ih (by omega))
    rw [e,f]
    refine Nat.mul_le_mul_right _ ?_
    have div : w-j = (w-j-1)+1 := by omega
    rw [Nat.mul_succ (w-j-1) k,show (w-j)*k = (w-j-1)*k+k by
      exact (congrArg (fun z => z*k) div).trans (Nat.succ_mul _ _)]
    omega

end Direct.Overlap
