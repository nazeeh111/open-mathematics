import Direct.Short
import Mathlib.Algebra.Group.Fin.Basic

/-! Cyclic windows from the uniform graph separation. A choice of disjoint
inspected intervals suffices for the tail estimate even though rerunning a
test from each watched position may revisit many bits. -/

open Finset Direct.Slots
open scoped Classical
noncomputable section

namespace Direct.Windows
variable {m : ℕ} [NeZero (m+m)]

def arc (p : Pos m) (h : ℕ) : Finset (Pos m) :=
  (range h).image fun k : ℕ => (p.1,p.2 + (k : Side m))

def spread (p : Pos m) (h : ℕ) : Finset (Pos m) :=
  arc p (h+h) ∪ (range h).image fun k : ℕ => (p.1,p.2 - (k : Side m))

theorem arc_size (p : Pos m) {h : ℕ} (cap : h ≤ m+m) : (arc p h).card = h := by
  unfold arc
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  have eq : (i : Side m) = (j : Side m) := add_left_cancel (congrArg Prod.snd e)
  have hval := congrArg Fin.val eq
  rw [Fin.val_natCast,Fin.val_natCast,
    Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le cap),
    Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le cap)] at hval
  exact hval

theorem spread_size (p : Pos m) (h : ℕ) : (spread p h).card ≤ 3*h := by
  refine (card_union_le _ _).trans ?_
  exact (Nat.add_le_add card_image_le card_image_le).trans
    (by rw [card_range,card_range]; omega)

theorem arc_first (p : Pos m) {h : ℕ} (pos : 0 < h) : p ∈ arc p h :=
  mem_image.mpr ⟨0,mem_range.mpr pos,by simp⟩

theorem arc_mono (p : Pos m) {h k : ℕ} (le : h ≤ k) : arc p h ⊆ arc p k :=
  image_mono _ (range_mono le)

theorem engulf {p s : Pos m} {h k : ℕ}
    (le : k ≤ h) (hit : ¬ Disjoint (arc p h) (arc s k)) : arc s k ⊆ spread p h := by
  obtain ⟨z,hp,hs⟩ := not_disjoint_iff.mp hit
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,e⟩ := mem_image.mp hs
  obtain ⟨row,eq⟩ := Prod.mk.inj e
  intro w hw
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
  simp only [mem_range] at hi hj ht
  by_cases pos : j ≤ i+t
  · apply mem_union_left
    refine mem_image.mpr ⟨i+t-j,mem_range.mpr (by omega),Prod.ext row.symm ?_⟩
    change p.2 + ((i+t-j : ℕ) : Side m) = s.2 + (t : Side m)
    have cut : ((i+t-j : ℕ) : Side m) = (i : Side m)+(t : Side m)-(j : Side m) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.sub_add_cancel pos, Nat.cast_add]
    rw [cut]
    calc
      _ = p.2 + (i : Side m) + (t : Side m) - (j : Side m) := by simp only [sub_eq_add_neg]; ac_rfl
      _ = _ := by rw [← eq,add_right_comm,add_sub_cancel_right]
  · apply mem_union_right
    refine mem_image.mpr ⟨j-(i+t),mem_range.mpr (by omega),Prod.ext row.symm ?_⟩
    change p.2 - ((j-(i+t) : ℕ) : Side m) = s.2 + (t : Side m)
    have cut : ((j-(i+t) : ℕ) : Side m) = (j : Side m)-((i : Side m)+(t : Side m)) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [cut,sub_eq_add_neg,neg_sub]
    calc
      _ = p.2 + (i : Side m) + (t : Side m) - (j : Side m) := by simp only [sub_eq_add_neg]; ac_rfl
      _ = _ := by rw [← eq,add_right_comm,add_sub_cancel_right]

/-- Longest first, including simultaneous tests on several circles. -/
theorem pack (J : Finset (Pos m)) (h : Pos m → ℕ) :
    ∃ D ⊆ J, (D : Set (Pos m)).PairwiseDisjoint (fun p => arc p (h p)) ∧
      (J.biUnion fun p => arc p (h p)).card ≤ 3 * ∑ p ∈ D, h p := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases eq_empty_or_nonempty J with rfl|ne
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨p,hp,big⟩ := exists_max_image J h ne
    let A := fun i => arc i (h i)
    let K := (J.erase p).filter fun i => Disjoint (A p) (A i)
    have sub : K ⊆ J.erase p := filter_subset _ _
    have less : K ⊂ J := Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset hp)
    obtain ⟨D,sD,disj,bound⟩ := ih K less
    have np : p ∉ D := fun hd => (mem_erase.mp (sub (sD hd))).1 rfl
    refine ⟨insert p D,insert_subset hp (sD.trans less.1),?_,?_⟩
    · intro a ha b hb neq
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact False.elim (neq rfl)
      · exact (mem_filter.mp (sD hb')).2
      · exact (mem_filter.mp (sD ha')).2.symm
      · exact disj ha' hb' neq
    have include_all : J.biUnion A ⊆ spread p (h p) ∪ K.biUnion A := by
      intro z hz
      obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
      by_cases eq : i = p
      · subst i
        exact mem_union_left _ (mem_union_left _ (arc_mono p (by omega : h p ≤ h p+h p) hz))
      by_cases d : Disjoint (A p) (A i)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨eq,hi⟩,d⟩,hz⟩)
      exact mem_union_left _ (engulf (big _ hi) d hz)
    rw [sum_insert np, mul_add]
    exact (card_le_card include_all).trans
      ((card_union_le _ _).trans (Nat.add_le_add (spread_size p _) bound))

end Direct.Windows
