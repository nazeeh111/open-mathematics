import Direct.SliceColors
import Direct.SliceCode

/-! Discard colors meeting a witness and extend on every surviving face. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X R I : Type} [DecidableEq X] [Fintype X] [Ring R]
    {H Z : I → Finset X} {J : Finset I} {d l a M : ℕ}
    {w : I → R} {p : X → ℕ} {W : Finset X} {r : X → Fin d}

def chart (r : X → Fin d) (J : Finset I) (H Z : I → Finset X)
    (w : I → R) (l : ℕ) (j : Fin d) :=
  if j ∈ badSet J H l r then ∅ else peakList (cut r j) (expansion J H Z w)

theorem in_chart {j : Fin d} (v : W ∈ chart r J H Z w l j) :
    W ∈ peakList (cut r j) (expansion J H Z w) := by
  unfold chart at v
  split at v
  · simp at v
  · exact v

theorem small_chart (j : Fin d) :
    (chart r J H Z w l j).card ≤ J.card * 2^(d*l) := by
  unfold chart
  split
  · simp
  · rename_i h
    refine count_peaks fun i m z => color_bound h m ?_
    exact fun x a => (mem_filter.mp (z a)).2

theorem hits_chart (u : d = 4*(a+1)) (v : 4*(badSet J H l r).card ≤ d)
    {P : Finset X} (k : P.card ≤ a) (sub : P ⊆ W)
    (nz : ∀ x, P ⊆ x → x ⊆ W → expansion J H Z w x ≠ 0) :
    ∃ Y ∈ listing (chart r J H Z w l) a, W ⊆ Y := by
  let A := badSet J H l r ∪ P.image r
  have m : A.card ≤ (badSet J H l r).card + P.card :=
    (card_union_le ..).trans (Nat.add_le_add (le_refl _) card_image_le)
  have b : a < (Aᶜ).card := by
    have z : A.card+(Aᶜ).card = d := by
      simp
    omega
  refine listed (r := r) b (fun j h => ?_)
  have e := mem_compl.mp h
  have q : j ∉ badSet J H l r := fun c => e (mem_union_left _ c)
  have inside : P ⊆ W ∩ cut r j := by
    intro i hi
    exact mem_inter.mpr ⟨sub hi,mem_filter.mpr
      ⟨mem_univ _,fun y => e (mem_union_right _ (mem_image.mpr ⟨i,hi,y⟩))⟩⟩
  rw [chart, if_neg q]
  exact extend_peak inter_subset_right (nz _ inside inter_subset_left)

theorem charge_chart (on : ∀ i, 1 ≤ p i) (pos : 1 ≤ M)
    (lim : ∀ j ∈ J, (∏ x ∈ H j ∪ Z j, p x) ≤ M)
    (v : W ∈ listing (chart r J H Z w l) a) :
    (∏ x ∈ Wᶜ, p x) ≤ M^d :=
  listed_cost v on pos (r := r) (fun _ _ h => peak_price on lim (in_chart h))

end Direct.Slice
