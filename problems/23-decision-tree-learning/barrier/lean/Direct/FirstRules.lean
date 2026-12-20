import Direct.FirstMajor

/-! From the exact first-match quantile to sparse positive conjunctions. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Rules

variable {n d k r : ℕ} {I : Type}

/-- A proposed kept-rule budget can be witnessed on the scanner. -/
def Budget (n d k r : ℕ) : Prop :=
  ∃ T ⊆ names (Scan.list n d), T.card ≤ k ∧
    2^n ≤ covered (Scan.list n d) T + r

theorem available (o : Full n d) (b : Budget n d k r) :
    ∃ T ⊆ names o, T.card ≤ k ∧
       (univ.filter fun u => o.rule u ∉ T).card ≤ r := by
  obtain ⟨J,s,t,h⟩ := b
  obtain ⟨T,ok,few,large⟩ := majorization o J s t
  refine ⟨T,ok,few,?_⟩
  let F := univ.filter (fun u => o.rule u ∈ T)
  have count : F.card = covered o T := by
    exact (sum_card_fiberwise_eq_card_filter univ T o.rule).symm
  have eq : (univ.filter fun u => o.rule u ∉ T) = univ \ F := by
    ext u
    simp [F]
  have g := card_sdiff_add_card_inter univ F
  rw [univ_inter, count, card_univ] at g
  have size : Fintype.card (Point n) = 2^n := by simp [Point]
  rw [size] at g
  rw [eq]
  omega

abbrev Enum (Y : Finset I) := Fin Y.card ≃ ↥Y

def index (Y : Finset I) : Enum Y :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm

def term (Y : Finset I) (B : I → Point n) (i : ℕ) :=
  if h : i < Y.card then B ((index Y ⟨i,h⟩).val) else ∅

theorem terminal (Y : Finset I) (B : I → Point n) (u : Point n) :
    ∃ j, term Y B j ⊆ u := ⟨Y.card, by simp [term]⟩

def order (Y : Finset I) (B : I → Point n)
    (w : ∀ y ∈ Y, (B y).card ≤ d) : Full n d where
  pos := term Y B
  neg _ := ∅
  rule u := Nat.find (terminal Y B u)
  success u := ⟨Nat.find_spec (terminal Y B u),disjoint_empty_left _⟩
  first u i hit := Nat.find_min' (terminal Y B u) hit.1
  width i := by
    simp only [card_empty,add_zero,term]
    split
    next h => exact w _ (index Y ⟨i,h⟩).property
    next => simp

theorem keep (Y : Finset I) (B : I → Point n)
    (w : ∀ y ∈ Y, (B y).card ≤ d) (T : Finset ℕ) :
    ∃ W ⊆ Y, W.card ≤ T.card ∧
      ∀ u : Point n, (order Y B w).rule u ∈ T →
        (∃ y ∈ Y, B y ⊆ u) → ∃ y ∈ W, B y ⊆ u := by
  let A := univ.filter (fun i : Fin Y.card => i.val ∈ T)
  let sel := fun i : Fin Y.card => (index Y i).val
  refine ⟨A.image sel,?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (index Y j).property
  · apply le_trans card_image_le
    exact card_le_card_of_injOn Fin.val (fun _ h => (mem_filter.mp h).2) Fin.val_injective.injOn
  intro u chosen any
  obtain ⟨y,hy,sub⟩ := any
  obtain ⟨i,hi⟩ := (index Y).surjective ⟨y,hy⟩
  have before : (order Y B w).rule u ≤ i.val := by
    apply (order Y B w).first
    change test (term Y B i.val) ∅ u
    refine ⟨?_,disjoint_empty_left _⟩
    rw [term,dif_pos i.isLt]
    simpa [hi] using sub
  let a := (order Y B w).rule u
  have small : a < Y.card := before.trans_lt i.isLt
  have here : term Y B a ⊆ u := ((order Y B w).success u).1
  rw [term,dif_pos small] at here
  exact ⟨sel ⟨a,small⟩,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,chosen⟩),here⟩

def missed (Y W : Finset I) (B : I → Point n) (u : Point n) : Prop :=
  (∃ y ∈ Y, B y ⊆ u) ∧ ¬ ∃ y ∈ W, B y ⊆ u

/-- A sub-DNF with an exact integer error budget on uniform points. -/
theorem compress (Y : Finset I) (B : I → Point n)
    (w : ∀ y ∈ Y, (B y).card ≤ d) (b : Budget n d k r) :
    ∃ W ⊆ Y, W.card ≤ k ∧ (univ.filter (missed Y W B)).card ≤ r := by
  obtain ⟨T,_,num,drop⟩ := available (order Y B w) b
  obtain ⟨W,sub,cost,hit⟩ := keep Y B w T
  refine ⟨W,sub,cost.trans num,le_trans (card_le_card ?_) drop⟩
  intro u hu
  obtain ⟨_,a,z⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_univ _,fun h => z (hit u h a)⟩
end Rules

end Direct.First
