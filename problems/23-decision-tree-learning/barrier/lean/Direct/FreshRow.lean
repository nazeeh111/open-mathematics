import Direct.Inspect
import Direct.Rare

/-! Row changes allowed in a graph with an explicitly bounded set of
pivots. This calculation also gives a change respecting fixed bits of a
putative certificate, where all other coordinates may be held constant. -/

open Finset Direct.Slots UniformBarrier
open scoped Classical
noncomputable section

namespace Direct.Windows

variable {m k : ℕ} {Y : Type} [DecidableEq Y]

def damage (S : Finset (Pos m ⊕ Y)) :=
  univ.filter fun p : Pos m => Sum.inl p ∈ S

def pins (S : Finset (Pos m ⊕ Y)) (i : Side m) :=
  (damage S).filter fun p => p.1 = i

def available (S : Finset (Pos m ⊕ Y)) (i : Side m) :=
  (row i).image Sum.inl \ S

theorem fresh {S : Finset (Pos m ⊕ Y)} (small : S.card < (m+m)*k) :
    ∃ i : Side m, (pins S i).card < k := by
  have count : ∑ i : Side m, (pins S i).card = (damage S).card := by
    simpa [pins] using sum_card_fiberwise_eq_card_filter (damage S) univ Prod.fst
  have bound : (damage S).card ≤ S.card := by
    have sub : (damage S).image Sum.inl ⊆ S := by
      rintro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp ha).2
    have h := card_le_card sub
    rwa [card_image_of_injective _ Sum.inl_injective] at h
  by_contra! h
  have b := sum_le_sum (s := univ) (fun i _ => h i)
  rw [count,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at b
  exact (not_lt_of_ge (b.trans bound)) small

theorem available_size (S : Finset (Pos m ⊕ Y)) (i : Side m) :
    (available S i).card ≤ m+m :=
  (card_le_card sdiff_subset).trans (card_image_le.trans (size_row i).le)

theorem clean_row {S : Finset (Pos m ⊕ Y)} {i : Side m} (low : (pins S i).card < k)
    {x : Input (Pos m ⊕ Y)} (eq : Agrees (available S i) x (fun _ => true)) :
    (holes (left x) (row i)).card < k := by
  refine lt_of_le_of_lt (card_le_card ?_) low
  intro p hp
  obtain ⟨own,zero⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,in_row.mp own⟩
  by_contra miss
  have val := eq (Sum.inl p) (mem_sdiff.mpr ⟨mem_image.mpr ⟨_,own,rfl⟩,miss⟩)
  exact Bool.false_ne_true (zero.symm.trans val)

theorem patch (S : Finset (Pos m ⊕ Y)) (i : Side m) (x : Input (Pos m ⊕ Y)) :
    ∃ y, Agrees S y x ∧ Agrees (available S i) y (fun _ => true) ∧
      right y = right x ∧ ∀ p : Pos m, p.1 ≠ i → left y p = left x p := by
  let y := fun p => if p ∈ available S i then true else x p
  refine ⟨y,?_,fun _ h => if_pos h,?_,?_⟩
  · exact fun _ h => if_neg (fun a => (mem_sdiff.mp a).2 h)
  · funext t
    apply if_neg
    intro h
    obtain ⟨p,_,e⟩ := mem_image.mp (mem_sdiff.mp h).1
    cases e
  intro p ne
  apply if_neg
  intro h
  obtain ⟨u,hu,e⟩ := mem_image.mp (mem_sdiff.mp h).1
  exact ne ((congrArg Prod.fst (Sum.inl.inj e)).symm.trans (in_row.mp hu))

end Direct.Windows
