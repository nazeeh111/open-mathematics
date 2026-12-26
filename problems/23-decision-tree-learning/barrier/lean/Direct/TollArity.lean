import Direct.TollDecide

/-! The inputs of maximum height can all stay free exactly when their signed term incidences allow it. -/

open Finset Direct.Band UniformBarrier Direct.Crown
open scoped Classical
noncomputable section
namespace Direct.Toll
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {p : Fb I} {M A : Finset I}
    {u v : I → ℕ} {r b : ℕ}

def heightOk (u : I → ℕ) (A : Finset I) (r : ℕ) :=
  ∀ i, u i + (if i ∈ A then 0 else 1) ≤ r

def tallest (u : I → ℕ) (b : ℕ) := univ.filter (fun i => u i = b)

theorem separate.smaller (ok : separate p M) (sub : A ⊆ M) : separate p A := by
  have pull : ∀ N, singleOn M N → singleOn A N :=
    fun _ h i t a j u b => h i (sub t) a j (sub u) b
  exact ⟨fun _ z => pull _ (ok.1 _ z),fun _ z => pull _ (ok.2 _ z)⟩

omit [Fintype I] in
theorem heightOk.lower (fit : heightOk u A r) (weak : ∀ i, v i ≤ u i) :
    heightOk v A r :=
  fun i => le_trans (Nat.add_le_add_right (weak i) _) (fit i)

theorem peak_iff (top : ∀ i, u i ≤ b) :
    (∃ M, separate p M ∧ heightOk u M b) ↔ separate p (tallest u b) := by
  constructor
  · rintro ⟨M,ok,budget⟩
    apply ok.smaller
    intro i hi
    have eq := (mem_filter.mp hi).2
    by_contra out
    have h := budget i
    rw [if_neg out] at h
    omega
  intro ok
  refine ⟨_,ok,?_⟩
  intro i
  have t := top i
  by_cases eq : u i = b
  · simp [tallest,eq]
  simp [tallest,eq]
  omega

omit [Fintype I] in
theorem full_step (A : Finset I) (top : ∀ i, u i ≤ b) :
    heightOk u A (b+1) := by
  intro i
  have h := top i
  split <;> omega

end Direct.Toll
