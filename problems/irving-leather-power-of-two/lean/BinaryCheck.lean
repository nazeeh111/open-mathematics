import BinaryProfile
import LatinTransfer

open StableMarriage IrvingLeather IrvingLeather.Binary
open IrvingLeather.LatinTransfer IrvingLeather.DualBound

/-- The strict model and the recurrence specialize to a universal
upper bound on profiles once attainment has been verified. -/
theorem remaining (k : ℕ) :
    maxStableMatchings (2^k) = irvingLeatherCount k ↔
    ∀ p : Profile (2^k), numStableMatchings p ≤ irvingLeatherCount k := by
  constructor
  · intro h p
    exact (SmallCases.profile_lower p).trans h.le
  · intro h
    exact le_antisymm (Finset.sup_le fun p _ => h p) (lower_all_powers k)

theorem original_target :
    (∀ k : ℕ, maxStableMatchings (2^k) = irvingLeatherCount k) ↔
    ∀ (k : ℕ) (p : Profile (2^k)), numStableMatchings p ≤ irvingLeatherCount k :=
  forall_congr' remaining

theorem latin_at_sixteen (p : Profile 16)
    (hc : ∀ m w, (p.manRank m w).val + (p.womanRank w m).val + 1 = 16) :
    numStableMatchings p ≤ 195472 ↔
      ¬(forms 195473 lastScore (decisions (permitted p hc) 15 0)
        (fun _ _ => 1) ()).Nonempty := by
  have h := latin_test p hc (by decide) 195473
  rw [← show 16 - 1 = 15 from rfl, ← h]
  omega

example : ∃ p : Profile 16, numStableMatchings p = 195472 ∧
    ∀ m w, (p.manRank m w).val + (p.womanRank w m).val + 1 = 16 :=
  ⟨profile 4,sixteen_witness,profile_complementary 4⟩

#print axioms original_target
#print axioms latin_at_sixteen
