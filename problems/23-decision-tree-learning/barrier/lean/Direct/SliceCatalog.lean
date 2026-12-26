import Direct.SliceDifference

/-! A short list after deleting one color. Its entries have bounded missing weight. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X R I : Type} [DecidableEq X] [Ring R]
    {U Y P : Finset X} {J : Finset I} {H Z : I → Finset X}
    {w : I → R} {M t : ℕ} {p : X → ℕ}

def expansion (J : Finset I) (H Z : I → Finset X) (w : I → R) (x : Finset X) : R :=
  ∑ j ∈ J, term (H j) (Z j) (w j) x

def peakList (U : Finset X) (f : Finset X → R) :=
  U.powerset.filter fun Y => f Y ≠ 0 ∧ ∀ A, Y ⊆ A → A ⊆ U → f A ≠ 0 → A ⊆ Y

theorem extend_peak {f : Finset X → R} (x : P ⊆ U) (h : f P ≠ 0) :
    ∃ Y ∈ peakList U f, P ⊆ Y := by
  let L := U.powerset.filter fun A => P ⊆ A ∧ f A ≠ 0
  have e : L.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr x, Subset.refl _, h⟩⟩
  obtain ⟨Y,m,g⟩ := exists_max_image L card e
  obtain ⟨d,b,c⟩ := mem_filter.mp m
  refine ⟨Y,mem_filter.mpr ⟨d,c,?_⟩,b⟩
  intro A a y l
  have t := g A (mem_filter.mpr ⟨mem_powerset.mpr y, b.trans a, l⟩)
  rw [eq_of_subset_of_card_le a t]

theorem peak_code (m : Y ∈ peakList U (expansion J H Z w)) :
    ∃ j ∈ J, H j ⊆ U ∧ U \ Y ⊆ H j ∪ Z j ∧
      ∃ B ∈ (H j).powerset, U \ (Z j ∪ B) = Y := by
  obtain ⟨d,b,c⟩ := mem_filter.mp m
  have a := mem_powerset.mp d
  have z := diff_maximal b c a
  unfold expansion at z
  obtain ⟨j,h,l⟩ := diff_member (g := fun i => term (H i) (Z i) (w i)) z
  exact ⟨j,h,recover_mask a l⟩

theorem count_peaks (short : ∀ j ∈ J, H j ⊆ U → (H j).card ≤ t) :
    (peakList U (expansion J H Z w)).card ≤ J.card * 2^t := by
  let A := J.filter fun j => H j ⊆ U
  let code := fun j => (H j).powerset.image (fun B => U \ (Z j ∪ B))
  have sub : peakList U (expansion J H Z w) ⊆ A.biUnion code := by
    intro Y m
    obtain ⟨j,h,b,_,B,e,r⟩ := peak_code m
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨h,b⟩,mem_image.mpr ⟨B,e,r⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    ∑ j ∈ A, (code j).card ≤ ∑ _j ∈ A, 2^t := by
      refine sum_le_sum (fun j hj => ?_)
      obtain ⟨e,l⟩ := mem_filter.mp hj
      exact card_image_le.trans (by
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (short _ e l))
    _ = A.card * 2^t := by simp
    _ ≤ J.card * 2^t := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

omit [DecidableEq X] in
theorem weight_mono {A B : Finset X} (on : ∀ x, 1 ≤ p x) (s : A ⊆ B) :
    (∏ x ∈ A, p x) ≤ ∏ x ∈ B, p x :=
  prod_le_prod_of_subset_of_one_le' s fun x _ _ => on x

theorem peak_price (on : ∀ x, 1 ≤ p x) (lim : ∀ j ∈ J, (∏ x ∈ H j ∪ Z j, p x) ≤ M)
    (m : Y ∈ peakList U (expansion J H Z w)) :
    (∏ x ∈ U \ Y, p x) ≤ M := by
  obtain ⟨j,h,_,s,_⟩ := peak_code m
  exact (weight_mono on s).trans (lim j h)

end Direct.Slice
