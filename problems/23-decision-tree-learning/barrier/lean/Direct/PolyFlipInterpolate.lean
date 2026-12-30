import Direct.PolyFlip
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! Interpolation from one stored setting for each successive block. -/

open Finset
namespace Direct.PolyFlip

variable {I J : Type} {d : ℕ} {p : (I → Bool) → ℝ} {A : ℝ}

/-- A vanishing top difference expresses the value at the empty selector
as a signed sum of all the others. There are exactly `2 ^ Q.card - 1` of them. -/
theorem empty_bound (Q : Finset J) (f : Finset J → ℝ)
    (zero : ∑ Z ∈ Q.powerset, (-1 : ℝ) ^ (Q.card - Z.card) * f Z = 0)
    (bound : ∀ Z : Finset J, Z.Nonempty → |f Z| ≤ A) :
    |f ∅| ≤ ((2 : ℝ) ^ Q.card - 1) * A := by
  classical
  let g (Z : Finset J) := (-1 : ℝ) ^ (Q.card - Z.card) * f Z
  have he : (∅ : Finset J) ∈ Q.powerset := mem_powerset.mpr (empty_subset _)
  have eq : g ∅ = -∑ Z ∈ Q.powerset.erase ∅, g Z := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_sum_erase _ _ he]
    exact zero
  have mag (Z : Finset J) : |g Z| = |f Z| := by
    unfold g
    rw [abs_mul, abs_neg_one_pow, one_mul]
  rw [← mag ∅, eq, abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _Z ∈ Q.powerset.erase ∅, A := by
      apply sum_le_sum
      intro Z hZ
      rw [mag]
      exact bound Z (nonempty_iff_ne_empty.mpr (mem_erase.mp hZ).1)
    _ = _ := by
      have one : 1 ≤ Q.powerset.card := card_pos.mpr ⟨∅, he⟩
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem he, Nat.cast_sub one,
        card_powerset, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Combine the saved words into a single word. Only the bits on each
word's own block matter. -/
theorem assemble (B : J → Finset I) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (y : J → I → Bool) : ∃ v : I → Bool, ∀ i, ∀ k ∈ B i, v k = y i k := by
  classical
  refine ⟨fun k => if h : ∃ j, k ∈ B j then y h.choose k else false, ?_⟩
  intro i k hk
  have h : ∃ j, k ∈ B j := ⟨i, hk⟩
  have e : h.choose = i := by
    by_contra ne
    exact disjoint_left.mp (hd ne) h.choose_spec hk
  change (if u : ∃ j, k ∈ B j then y u.choose k else false) = y i k
  rw [dif_pos h, e]

variable [DecidableEq I]

/-- For a nonempty selector, earlier blocks keep their original bits and
the least selected block uses its stored bits. No later bit is constrained. -/
theorem earliest [LinearOrder J] (B : J → Finset I)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x z v : I → Bool)
    (hz : ∀ i, ∀ k ∈ B i, z k = x k) {Z : Finset J} (hZ : Z.Nonempty) :
    (∀ j, j < Z.min' hZ → ∀ k ∈ B j, switch B z v Z k = x k) ∧
    (∀ k ∈ B (Z.min' hZ), switch B z v Z k = v k) := by
  constructor
  · intro j hj k hk
    have out : k ∉ Z.biUnion B := by
      intro h
      obtain ⟨i, hi, hki⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd (hj.trans_le (Z.min'_le i hi)).ne) hk hki
    exact (if_neg out).trans (hz j k hk)
  · intro k hk
    exact if_pos (mem_biUnion.mpr ⟨Z.min' hZ, Z.min'_mem hZ, hk⟩)

/-- Every word agreeing with the original word on all blocks obeys the
interpolated bound, even when its remaining bits are arbitrary. -/
theorem interpolate (hp : DegreeLE d p) (B : Fin (d + 1) → Finset I)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (x : I → Bool) (y : Fin (d + 1) → I → Bool)
    (hs : ∀ i (w : I → Bool), (∀ j, j < i → ∀ k ∈ B j, w k = x k) →
      (∀ k ∈ B i, w k = y i k) → |p w| ≤ A)
    (z : I → Bool) (hz : ∀ i, ∀ k ∈ B i, z k = x k) :
    |p z| ≤ ((2 : ℝ) ^ (d + 1) - 1) * A := by
  obtain ⟨v, hv⟩ := assemble B hd y
  have n : (univ : Finset (Fin (d + 1))).card = d + 1 := Finset.card_fin _
  have zero := alternating_zero hp (Q := univ) (B := B)
    (fun _ _ _ _ ne => hd ne) (by rw [n]; exact Nat.lt_succ_self _) z v
  let f (Z : Finset (Fin (d + 1))) := p (switch B z v Z)
  have h (Z : Finset (Fin (d + 1))) (hZ : Z.Nonempty) : |f Z| ≤ A := by
    obtain ⟨prev, now⟩ := earliest B hd x z v hz hZ
    apply hs (Z.min' hZ) _ prev
    intro k hk
    exact (now k hk).trans (hv _ k hk)
  have e : switch B z v ∅ = z := by
    funext k
    simp [switch]
  simpa only [f, e, n] using empty_bound univ f zero h

end Direct.PolyFlip
