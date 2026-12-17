import Direct.StableLift

/-! Stability of the parity extremizers and uniqueness of the recovered support. -/

open Finset UniformBarrier Direct.Oracle Direct.Primes Direct.Primes.Depth
open scoped Classical
noncomputable section
namespace Direct.Stability
set_option maxHeartbeats 1900000

variable {I : Type} [DecidableEq I] [Fintype I] {f : Fn I} {A P : Finset I} {d : ℕ}

/-- Construct some signed d-parity with discrepancy at most one half the
deficit of total influence. All counts are on the original full cube. -/
theorem stable (fit : d ≤ A.card) (support : Uses A f) (real : Realized d f) :
    ∃ P ⊆ A, P.card = d ∧ ∃ p : Fn I, parityOn P p ∧
      2*ham f p + mass f ≤ d * Fintype.card (Input I) := by
  induction d generalizing A f with
  | zero =>
    obtain ⟨T,cost,rfl⟩ := real
    cases T with
    | leaf v =>
      refine ⟨∅,empty_subset _,rfl,fun _ => v,?_,?_⟩
      · simp [parityOn]
      simp [ham,mass,edges,UniformBarrier.Tree.run]
    | ask i l r =>
      rw [height] at cost
      omega
  | succ d ih =>
    obtain ⟨i,mem,lower⟩ := pick fit support real
    have enough : d ≤ (A.erase i).card := by rw [card_erase_of_mem mem]; omega
    have uses (b : Bool) : Uses (A.erase i) (step f i b) := by
      have eq : A.erase i = A \ {i} := by ext; simp [and_comm]
      rw [eq]
      exact support.fix {i} (fun _ => b)
    obtain ⟨b,hb⟩ : ∃ b, mass (step f i false) + mass (step f i true) ≤
        2*mass (step f i b) := by
      rcases le_total (mass (step f i false)) (mass (step f i true)) with a|a
      · exact ⟨true,by omega⟩
      exact ⟨false,by omega⟩
    obtain ⟨Q,sub,size,p,par,cost⟩ := ih enough (uses b) (lower b)
    have off : i ∉ Q := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert i Q,insert_subset mem (Subset.trans sub (erase_subset _ _)),
      by rw [card_insert_of_not_mem off,size],extend i b p,add_bit off par b,?_⟩
    have h := from_child (f := f) off par b
    have diag := branch f i
    rw [Nat.succ_mul d]
    omega

theorem apart {p q : Fn I} {Q : Finset I} (left : parityOn P p)
    (right : parityOn Q q) (ne : P ≠ Q) :
    2 * ham p q = Fintype.card (Input I) := by
  obtain ⟨i,hit⟩ : ∃ i, ¬ (i ∈ P ↔ i ∈ Q) := by
    by_contra! equality
    exact ne (Finset.ext equality)
  let F := fun x => if p x = q x then 0 else 1
  have eq : ∑ x, F (turn i x) = ham p q := Equiv.sum_comp (flipE i) F
  have decomp : 2 * ham p q = ham p q + ∑ x, F (turn i x) := by rw [eq,two_mul]
  rw [decomp,ham,← sum_add_distrib]
  have ee : (∑ _x : Input I, (1 : ℕ)) = Fintype.card (Input I) := by simp
  refine Eq.trans (sum_congr rfl ?_) ee
  intro x _
  simp only [F,left x i,right x i]
  by_cases a : i ∈ P <;> by_cases b : i ∈ Q <;> simp [a,b] at hit ⊢ <;>
    cases p x <;> cases q x <;> decide

theorem unique {p q : Fn I} {Q : Finset I} (left : parityOn P p)
    (right : parityOn Q q) (hp : 4 * ham f p < Fintype.card (Input I))
    (hq : 4 * ham f q < Fintype.card (Input I)) : P = Q := by
  by_contra ne
  have h := apart left right ne
  have b := triangle p f q
  rw [swap p f] at b
  omega

end Direct.Stability
