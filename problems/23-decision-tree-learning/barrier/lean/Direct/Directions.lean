import Direct.Repair

/-! Each prescribed evaluation point has a line with enough known
values. At every nonzero parameter the map from directions to values
is injective. The direction selected depends on the erasures only. -/

open Finset
open scoped BigOperators Classical
noncomputable section

namespace Direct.Coding

variable {F V G : Type} [Fintype F] [Zero F] [Fintype V] [Nonempty V]

theorem good_direction (line : V → F → V)
    (one : ∀ t : F, t ≠ 0 → Function.Injective (fun w => line w t))
    (Z : Finset V) (few : 16*Z.card ≤ Fintype.card V)
    {d : ℕ} (room : 2*(d+1) ≤ Fintype.card F) :
    ∃ w : V, ∃ T : Finset F, d < T.card ∧ ∀ t ∈ T, line w t ∉ Z := by
  let S := (univ : Finset F).erase 0
  let hits := fun w => S.filter fun t => line w t ∈ Z
  let miss := fun w => S.filter fun t => line w t ∉ Z
  have all : S.card+1 = Fintype.card F := by
    simp only [S,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have count : ∑ w : V, (hits w).card =
      ∑ t ∈ S, (univ.filter fun w => line w t ∈ Z).card := by
    simp only [hits,card_filter]
    rw [sum_comm]
  have cap : ∑ w : V, (hits w).card ≤ S.card*Z.card := by
    rw [count,← Nat.cast_id S.card,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t ht
    apply card_le_card_of_injOn (fun w => line w t)
    · exact fun w hw => (mem_filter.mp hw).2
    exact (one t (mem_erase.mp ht).1).injOn
  by_contra! fail
  have high : ∀ w, Fintype.card F ≤ 2*(hits w).card := by
    intro w
    have low : (miss w).card ≤ d := by
      by_contra! more
      obtain ⟨t,ht,inZ⟩ := fail w (miss w) more
      exact (mem_filter.mp ht).2 inZ
    have sum : (hits w).card + (miss w).card = S.card :=
      filter_card_add_filter_neg_card_eq_card (s := S) (fun t => line w t ∈ Z)
    omega
  have lower := sum_le_sum (s := univ) (fun w _ => high w)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at lower
  have inside := cap.trans (Nat.mul_le_mul_right Z.card (card_le_univ S))
  have pos := Nat.mul_pos (Fintype.card_pos (α := V)) (by omega : 0 < Fintype.card F)
  linarith only [lower,inside,pos,Nat.mul_le_mul_left (Fintype.card F) few]

/-- Convert interpolation on a suitable line into the precise
erasure statement used in the concatenation proof. -/
def from_lines {b d : ℕ} (encode : (G → Word b) → V → Word b)
    (add : ∀ x y, encode (x+y) = encode x + encode y)
    (line : G → V → F → V)
    (one : ∀ g t, t ≠ 0 → Function.Injective (fun w => line g w t))
    (room : 2*(d+1) ≤ Fintype.card F)
    (poly : ∀ g w (T : Finset F), d < T.card →
      ∀ x, (∀ t ∈ T, encode x (line g w t) = 0) → x g = 0) :
    Outer G V b (Fintype.card F) where
  encode := encode
  add := add
  erasures := by
    intro Z few g
    obtain ⟨w,T,long,clean⟩ := good_direction (line g) (one g) Z few room
    refine ⟨T.image (line g w),card_image_le.trans (card_le_univ T),?_,?_⟩
    · intro v hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      exact clean _ ht
    intro x vanish
    exact poly g w T long x (fun t ht => vanish _ (mem_image_of_mem _ ht))

end Direct.Coding
