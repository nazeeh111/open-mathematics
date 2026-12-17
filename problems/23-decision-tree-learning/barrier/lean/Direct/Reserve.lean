import Direct.Cylinders
import Direct.WindowForce

/-! Reserve one common set of k coordinates per row and never change it.
Even after earlier pins, fewer than 2k zeros remain. -/

open Finset UniformBarrier Direct.Slots
open scoped Classical
noncomputable section
namespace Direct.Windows
variable {m k : ℕ} [NeZero (m+m)]
  {r : Rank m} {G : Finset (Extra m)} {f : Input (Wire m) → Prop}

theorem margin_rise (scale : m = 512*k) (keeps : Keeps r G f)
    {x : Input (Wire m)} {i : Side m} (few : (holes (left x) (row i)).card < 2*k)
    (clean : ¬hazard r G x) : f x := by
  have small : 384*(holes (left x) (row i)).card < m+m := by omega
  have a : rich (left x) i := by unfold rich; omega
  have clear := untouched a (fun h => clean (.inl h))
  have size := (robust_margin small).le
  have full : wins r (left x) i := by
    refine ⟨size,?_,le_of_not_gt (fun h => clear (.inr ⟨_,size,h⟩))⟩
    intro p hp high
    exact clear (.inl ⟨p.1,(mem_filter.mp hp).2.1,high_few high⟩)
  exact keeps x ⟨i,full⟩ (fun h => clean (.inr ⟨⟨i,a⟩,h⟩))

theorem spare_row (scale : m = 512*k) (keeps : Keeps r G f) :
    Nonempty (Forcing (Side m) f (hazard r G) (1023*k) ((m+m)*k)) := by
  have ex : ∀ i : Side m, ∃ R ⊆ row i, R.card = k :=
    fun i => exists_subset_card_eq (s := row i) (by rw [size_row]; omega)
  choose R subset count using ex
  let T := fun i : Side m => ((row i) \ R i).image (Sum.inl : Pos m → Wire m)
  refine ⟨T,?_,?_⟩
  · intro i
    apply card_image_le.trans
    rw [card_sdiff (subset i),size_row,count]
    omega
  intro S small
  obtain ⟨i,few⟩ := fresh small
  refine ⟨i,?_⟩
  intro x fill
  by_cases bad : hazard r G x
  · exact Or.inr bad
  refine Or.inl (margin_rise scale keeps (i := i) ?_ bad)
  have sub : holes (left x) (row i) ⊆ pins S i ∪ R i := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    by_cases leave : p ∈ R i
    · exact mem_union_right _ leave
    by_cases outside : Sum.inl p ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,outside⟩,in_row.mp a⟩)
    exfalso
    have one := fill (Sum.inl p) (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨a,leave⟩,rfl⟩) outside
    exact Bool.false_ne_true (b.symm.trans one)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [count] at h
  omega

omit [NeZero (m+m)] in
theorem row_count (scale : m = 512*k) (large : 20 ≤ k) :
    Fintype.card (Side m) ≤ 2^(k-5) := by
  rw [Fintype.card_fin,scale]
  clear scale
  induction k,large using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [show k+1-5 = k-5+1 by omega,pow_succ]
    omega

end Direct.Windows
