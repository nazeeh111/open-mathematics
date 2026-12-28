import Monotone.Slot

/-! Projection by growing a set of witnessed coordinates. A test slot
in a phase is represented by its final simulated word and every bit
read along its path. Real controls are fixed in this argument. -/
namespace CubeTree.WitnessPlay
open Finset
variable {I : Type} [DecidableEq I]

def cert (f : (I → Bool) → Bool) (H : Finset I) (a : I → Bool) : Prop :=
  ∀ z, (∀ i ∈ H, z i = a i) → f z = true

/-- On a failed branch, the observed bits already certify zero.
This is what makes a previously unseen disagreement necessary. -/
def failed (f : (I → Bool) → Bool) (D : Finset I) (y : I → Bool) : Prop :=
  ∀ z, (∀ i ∈ D, z i = y i) → f z = false

theorem new_bit {f : (I → Bool) → Bool} {H S D : Finset I} {a y : I → Bool}
    (win : cert f H a) (miss : failed f D y)
    (old : ∀ i ∈ H ∩ S, y i = a i) :
    ∃ i ∈ H, i ∈ D ∧ i ∉ S := by
  by_contra absent
  let z : I → Bool := fun i => if i ∈ D then y i else a i
  have zero := miss z (by intro i hi; simp [z,hi])
  have one := win z (by
    intro i hi
    by_cases e : i ∈ D
    · have s : i ∈ S := by
        by_contra h
        exact absent ⟨i,hi,e,h⟩
      simpa [z,e] using old i (mem_inter.mpr ⟨hi,s⟩)
    · simp [z,e])
  exact Bool.false_ne_true (zero.symm.trans one)

/-- A fully failed phase. The old-word coverage is needed for all
patterns on at most r positions of the previously known set. -/
def phase (f : (I → Bool) → Bool) (r : ℕ) (S T : Finset I) : Prop :=
  S ⊆ T ∧ ∀ J ⊆ S, J.card ≤ r → ∀ a : I → Bool,
    ∃ (D : Finset I) (y : I → Bool), D ⊆ T ∧ failed f D y ∧ ∀ i ∈ J, y i = a i

theorem progress {f : (I → Bool) → Bool} {r : ℕ} {S T H : Finset I}
    {a : I → Bool} (win : cert f H a) (small : H.card ≤ r) (step : phase f r S T) :
    (H ∩ S).card < (H ∩ T).card := by
  obtain ⟨sub,play⟩ := step
  obtain ⟨D,y,inc,miss,old⟩ := play (H ∩ S) inter_subset_right
    ((card_le_card inter_subset_left).trans small) a
  obtain ⟨i,hi,e,no⟩ := new_bit win miss old
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨u,v⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨u,sub v⟩
  · intro back
    exact no (mem_inter.mp (back (mem_inter.mpr ⟨hi,inc e⟩))).2

theorem projection {f : (I → Bool) → Bool} {r : ℕ} (S : ℕ → Finset I)
    (plays : ∀ t ≤ r, phase f r (S t) (S (t+1)))
    (promise : (∃ y, f y = true) → ∃ (H : Finset I) (a : I → Bool), H.card ≤ r ∧ cert f H a) :
    ∀ y, f y = false := by
  intro y
  cases e : f y with
  | false => rfl
  | true =>
    obtain ⟨H,a,small,win⟩ := promise ⟨y,e⟩
    have count (t : ℕ) (lim : t ≤ r+1) : t ≤ (H ∩ S t).card := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have add := progress win small (plays t (by omega))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) add)
    have bound : r+1 ≤ H.card :=
      (count (r+1) le_rfl).trans (card_le_card inter_subset_left)
    omega

theorem discoveries (seen : ℕ → Finset I) (d t : ℕ)
    (start : seen 0 = ∅)
    (step : ∀ j < t, (seen (j+1) \ seen j).card ≤ d) :
    (seen t).card ≤ t*d := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    have old := ih (fun j hj => step j (by omega))
    have now := step t (by omega)
    have split := card_sdiff_add_card_inter (seen (t+1)) (seen t)
    have hi : (seen (t+1) ∩ seen t).card ≤ (seen t).card := card_le_card inter_subset_right
    rw [Nat.succ_mul]; omega

end CubeTree.WitnessPlay
