import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! The disjoint set estimate for a fixed marking in Section 7.
For each mark v, hit v lists the (at most two) possible replacements
that could contain v, retaining the identity of each replacement. -/

namespace IrvingLeather.GroupPacking
open Finset
set_option maxHeartbeats 1600000
variable {α β : Type*} [DecidableEq α]

def valid (hit : β → Finset α) (M : Finset β) (s : Finset α) :=
  (∀ v ∈ M, ∃! i, i ∈ s ∧ i ∈ hit v) ∧
  (∀ i ∈ s, ∃ v ∈ M, i ∈ hit v)

def weight (s : Finset α) := (1/2:ℚ)^s.card

lemma remove {hit : β → Finset α} {M : Finset β} {s : Finset α}
    (h : valid hit M s) {i : α} (hi : i ∈ s) :
    valid hit (M.filter (fun v => i ∉ hit v)) (s.erase i) := by
  constructor
  · intro v hv
    obtain ⟨vm, vn⟩ := mem_filter.mp hv
    obtain ⟨j,⟨js,jv⟩,un⟩ := h.1 v vm
    refine ⟨j, ⟨mem_erase.mpr ⟨?_,js⟩,jv⟩,?_⟩
    · intro e
      exact vn (e ▸ jv)
    · intro k hk
      exact un k ⟨(mem_erase.mp hk.1).2,hk.2⟩
  · intro j hj
    obtain ⟨ne,js⟩ := mem_erase.mp hj
    obtain ⟨v,vm,jv⟩ := h.2 j js
    refine ⟨v,mem_filter.mpr ⟨vm,?_⟩,jv⟩
    intro iv
    exact ne ((h.1 v vm).unique ⟨js,jv⟩ ⟨hi,iv⟩)

theorem packing (hit : β → Finset α) (degree : ∀ v, (hit v).card ≤ 2)
    (M : Finset β) (D : Finset (Finset α)) (h : ∀ s ∈ D, valid hit M s) :
    ∑ s ∈ D, weight s ≤ 1 := by
  induction M using Finset.strongInductionOn generalizing D with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with em|⟨v,hv⟩
    · have sub : D ⊆ {∅} := by
        intro s hs
        apply mem_singleton.mpr
        ext i
        constructor
        · intro hi
          obtain ⟨u,hu,_⟩ := (h s hs).2 i hi
          simp [em] at hu
        · intro hi
          simp at hi
      calc
        _ ≤ ∑ s ∈ ({∅} : Finset (Finset α)), weight s :=
          sum_le_sum_of_subset_of_nonneg sub (by
            intro s _ _
            exact pow_nonneg (by norm_num : (0:ℚ) ≤ 1/2) _)
        _ = 1 := by simp [weight]
    have one (s : Finset α) (hs : s ∈ D) :
        weight s = ∑ i ∈ hit v, if i ∈ s then weight s else 0 := by
      obtain ⟨i,⟨iS,iv⟩,uniq⟩ := (h s hs).1 v hv
      rw [sum_eq_single_of_mem i iv,if_pos iS]
      intro j jv ne
      exact if_neg (fun js => ne (uniq j ⟨js,jv⟩))
    calc
      _ = ∑ i ∈ hit v, ∑ s ∈ D, if i ∈ s then weight s else 0 := by
        rw [sum_comm]
        exact sum_congr rfl one
      _ ≤ ∑ _i ∈ hit v, (1/2:ℚ) := by
        apply sum_le_sum
        intro i iv
        let E := D.filter (fun s => i ∈ s)
        let rest := M.filter (fun u => i ∉ hit u)
        have smaller : rest ⊂ M := by
          refine ⟨filter_subset _ _,?_⟩
          intro sub
          exact (mem_filter.mp (sub hv)).2 iv
        have subvalid : ∀ t ∈ E.image (fun s => s.erase i), valid hit rest t := by
          intro t ht
          obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
          exact remove (h s (mem_filter.mp hs).1) (mem_filter.mp hs).2
        have inj : Set.InjOn (fun s : Finset α => s.erase i) ↑E := by
          intro a ha b hb hab
          have x : a.erase i = b.erase i := hab
          rw [← insert_erase (mem_filter.mp (show a ∈ E from ha)).2,
              ← insert_erase (mem_filter.mp (show b ∈ E from hb)).2,x]
        have low := ih rest smaller _ subvalid
        rw [sum_image inj] at low
        rw [← sum_filter]
        change ∑ s ∈ E, weight s ≤ _
        calc
          _ = (∑ s ∈ E, weight (s.erase i)) * (1/2:ℚ) := by
            rw [sum_mul]
            apply sum_congr rfl
            intro s hs
            unfold weight
            rw [← pow_succ,card_erase_add_one (mem_filter.mp hs).2]
          _ ≤ 1/2 := by
            exact (mul_le_mul_of_nonneg_right low (by norm_num : (0:ℚ) ≤ 1/2)).trans
              (by norm_num)
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul]
        have h2 : ((hit v).card : ℚ) ≤ 2 := by exact_mod_cast degree v
        exact (mul_le_mul_of_nonneg_right h2 (by norm_num : (0:ℚ) ≤ 1/2)).trans
          (by norm_num)

#print axioms packing
end IrvingLeather.GroupPacking
