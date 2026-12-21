import Direct.ComparePivot

/-! An optimal order for the largest number of leaves ending at one test. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Compare
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I]

def peaks (f : Labels I) (K : Bool → ListOf I) (π : I → ℕ) (P : ℕ) :=
  ∀ j, (bucket f K (prefixSet π j) j).card ≤ P

def peels (f : Labels I) (K : Bool → ListOf I) (π : I → ℕ) :=
  ∀ j i, i ∈ prefixSet π j →
    (bucket f K (prefixSet π j) j).card ≤ (bucket f K (prefixSet π j) i).card

omit [DecidableEq I] in
theorem latest (π : I → ℕ) (V : Finset I) (a : V.Nonempty) :
    ∃ j ∈ V, V ⊆ prefixSet π j := by
  obtain ⟨i,hi,p⟩ := exists_max_image V π a
  exact ⟨i,hi,fun j hj => mem_filter.mpr ⟨mem_univ _,p j hj⟩⟩

/-- All orders on all larger lists pay at least the current greedy
peak. The proof uses only a single maximal position on a subset. -/
theorem optimal {f : Labels I} {K H : Bool → ListOf I} {π σ : I → ℕ}
    {P : ℕ} (le : ∀ b, K b ⊆ H b) (g : peels f K π) (other : peaks f H σ P) :
    peaks f K π P := by
  intro j
  obtain ⟨i,hi,v⟩ := latest σ (prefixSet π j)
    ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  exact (g j i hi).trans ((card_le_card (monotone_bucket f le v i)).trans (other i))

/-- If every terminal pattern in the chosen order was covered by the
known terms, the order attains the optimum over all permutations. -/
theorem bottleneck {f : Labels I} {K : Bool → ListOf I} {π σ : I → ℕ}
    {P : ℕ} (le : ∀ b, K b ⊆ full f b) (g : peels f K π)
    (coverage : ∀ j b X, terminal f b (prefixSet π j) j X → generates (K b) X)
    (other : peaks f (full f) σ P) : peaks f (full f) π P := by
  intro j
  have x := optimal le g other j
  refine le_trans (card_le_card ?_) x
  intro p hp
  have v := full_bucket.mp hp
  exact mem_filter.mpr ⟨mem_univ _,v,coverage _ _ _ v⟩

theorem obstruction {f : Labels I} {K : Bool → ListOf I} {π : I → ℕ}
    {V : Finset I} {P : ℕ} (a : V.Nonempty)
    (cost : ∀ i ∈ V, P < (bucket f K V i).card)
    (le : ∀ b, K b ⊆ full f b) : ¬peaks f (full f) π P := by
  intro cheap
  obtain ⟨i,h,v⟩ := latest π V a
  exact not_lt_of_ge ((card_le_card (monotone_bucket f le v i)).trans (cheap i)) (cost i h)

end Direct.Compare
