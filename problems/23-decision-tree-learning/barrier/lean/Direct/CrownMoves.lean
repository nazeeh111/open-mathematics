import Direct.CrownMatrix

/-! Descent on the distance to a fixed compatible exterior. -/

open Finset Direct.Band UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Crown
set_option maxHeartbeats 265000

variable {I : Type} [DecidableEq I] [Fintype I] {S : Finset I} {f : Fb I}
    {x y u : Input I}

def mismatch (x y : Input I) := univ.filter (fun i => x i ≠ y i)

omit [DecidableEq I] in
theorem mismatch_mem {i : I} : i ∈ mismatch x y ↔ x i ≠ y i := by
  simp [mismatch]

theorem decreases {i : I} (hi : x i ≠ y i) :
    (mismatch (pin x i (y i)) y).card < (mismatch x y).card := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro k hk
    by_cases ki : k = i
    · simp [mismatch_mem,pin,ki] at hk
    simpa only [mismatch_mem,pin,if_neg ki] using hk
  intro sub
  have ne := mismatch_mem.mp (sub (mismatch_mem.mpr hi))
  simp [pin] at ne

/-- The active endpoint can always be moved toward the reference, or it
yields a forced test between the two domains. -/
theorem descent (h : increasing f) (a : live (slice f S x))
    (e : live (slice f S y)) (bad : slice f S x u ≠ slice f S y u)
    (away : ∀ i ∈ S, x i = y i) :
    (∃ i ∈ mismatch x y, needed f S i) ∨
    ∃ i, x i ≠ y i ∧ live (slice f S (pin x i (y i))) ∧
      slice f S (pin x i (y i)) u ≠ slice f S y u := by
  by_cases stuck : ∀ i, x i ≠ y i → ¬ live (slice f S (pin x i (y i)))
  · have diff := fun eq : slice f S x = slice f S y => bad (congrFun eq u)
    obtain ⟨i,hi,t⟩ := force_matrix h a e diff away stuck
    refine Or.inl ⟨i,mismatch_mem.mpr ?_,t⟩
    rcases mem_union.mp hi with p|q
    · exact (change_mem.mp p).1
    exact (change_mem.mp q).1
  push_neg at stuck
  obtain ⟨i,ne,active⟩ := stuck
  by_cases p : slice f S (pin x i (y i)) u = slice f S y u
  · refine Or.inl ⟨i,mismatch_mem.mpr ne,moved_forced (u := u) a active ?_⟩
    rw [p]
    exact bad
  exact Or.inr ⟨i,ne,active,p⟩

theorem enlarge (h : increasing f) (e : live (slice f S y)) (d : ℕ)
    (bound : (mismatch x y).card ≤ d) (a : live (slice f S x))
    (bad : slice f S x u ≠ slice f S y u) (away : ∀ i ∈ S, x i = y i) :
    ∃ i, needed f S i := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    rcases descent h a e bad away with ⟨i,_,yes⟩|⟨i,ne,ac,neq⟩
    · exact ⟨_,yes⟩
    apply ih _ (lt_of_lt_of_le (decreases ne) bound) le_rfl ac neq
    intro j hj
    have ji : j ≠ i := by rintro rfl; exact ne (away _ hj)
    simp [pin,ji,away j hj]

end Direct.Crown
