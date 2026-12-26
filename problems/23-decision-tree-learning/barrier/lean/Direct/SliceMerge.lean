import Direct.SliceCatalog

/-! Combining support points with one possible omission per position. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.Slice
set_option maxHeartbeats 360000

variable {X : Type} [DecidableEq X] [Fintype X] {d a M : ℕ}
    {r : X → Fin d} {I : Finset (Fin d)} {Y : Fin d → Finset X}
    {W P : Finset X} {p : X → ℕ}

def cut (r : X → Fin d) (j : Fin d) := univ.filter fun x => r x ≠ j

def missedAt (I : Finset (Fin d)) (Y : Fin d → Finset X) (x : X) :=
  I.filter fun j => x ∉ Y j

def combine (I : Finset (Fin d)) (Y : Fin d → Finset X) :=
  univ.filter fun x => (missedAt I Y x).card ≤ 1

theorem combine_extends
    (h : ∀ j ∈ I, W ∩ cut r j ⊆ Y j) :
    W ⊆ combine I Y := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have b : missedAt I Y x ⊆ {r x} := by
    intro j hj
    obtain ⟨e,v⟩ := mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra q
    exact v (h j e (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, Ne.symm q⟩⟩))
  exact (card_le_card b).trans (by simp)

theorem combine_avoids (k : P.card ≤ a) (size : a < I.card)
    (q : ∀ j ∈ I, ¬P ⊆ Y j) :
    ¬P ⊆ combine I Y := by
  intro u
  have sub : I ⊆ P.biUnion (missedAt I Y) := by
    intro j hj
    obtain ⟨x,hx,hy⟩ := not_subset.mp (q j hj)
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,hy⟩⟩
  apply not_le_of_gt size
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (g := fun _ => (1:ℕ))
    (fun x hx => (mem_filter.mp (u hx)).2)).trans (by simpa using k)

theorem genuine_missing :
    (combine I Y)ᶜ ⊆ I.biUnion (fun j => cut r j \ Y j) := by
  intro x hx
  by_contra e
  apply mem_compl.mp hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have b : missedAt I Y x ⊆ {r x} := by
    intro j hj
    obtain ⟨m,n⟩ := mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra q
    exact e (mem_biUnion.mpr ⟨j,m,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,Ne.symm q⟩,n⟩⟩)
  exact (card_le_card b).trans (by simp)

omit [Fintype X] in
theorem joined_product {A : Fin d → Finset X}
    (on : ∀ x, 1 ≤ p x) (lim : ∀ j ∈ I, (∏ x ∈ A j, p x) ≤ M) :
    (∏ x ∈ I.biUnion A, p x) ≤ M^I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have rest := ih fun i hi => lim i (mem_insert_of_mem hi)
    have step : (insert j J).biUnion A = A j ∪ J.biUnion A := by
      ext i
      simp only [mem_biUnion, mem_insert, mem_union]
      constructor
      · rintro ⟨k,rfl|e,m⟩
        · exact Or.inl m
        · exact Or.inr ⟨k,e,m⟩
      · rintro (m|⟨k,e,m⟩)
        · exact ⟨j,Or.inl rfl,m⟩
        · exact ⟨k,Or.inr e,m⟩
    rw [step, card_insert_of_not_mem hj, pow_succ']
    have one : 1 ≤ ∏ x ∈ A j ∩ J.biUnion A, p x := by
      simpa using weight_mono on (empty_subset (A j ∩ J.biUnion A))
    exact (Nat.le_mul_of_pos_right _ one).trans
      ((prod_union_inter (f := p) (s₁ := A j) (s₂ := J.biUnion A)).trans_le (Nat.mul_le_mul (lim j (mem_insert_self ..)) rest))

theorem combine_price (on : ∀ x, 1 ≤ p x) (pos : 1 ≤ M)
    (lim : ∀ j ∈ I, (∏ x ∈ cut r j \ Y j, p x) ≤ M) :
    (∏ x ∈ (combine I Y)ᶜ, p x) ≤ M^d := by
  have z : I.card ≤ d := by simpa using card_le_univ I
  exact (weight_mono on (genuine_missing (r := r))).trans
    ((joined_product on lim).trans (Nat.pow_le_pow_right pos z))

end Direct.Slice
