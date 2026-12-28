import Direct.FairTable
import Direct.FairCompose

/-!
A cell is described by the coordinates it fixes at a point. Stability
of this choice under changes outside the fixed coordinates expresses
the disjointness of the partition. The lower bound applies even to
subcubes which are not part of this particular partition.
-/

open UniformBarrier Finset
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1200000

structure Cells {I : Type} (f : Input I → Bool) (k : ℕ) where
  pins : Input I → Finset I
  width (x) : (pins x).card = k
  stable (x y) : (∀ i ∈ pins x, x i = y i) → pins x = pins y ∧ f x = f y

def Lower {I : Type} (f : Input I → Bool) (k : ℕ) : Prop :=
  ∀ (x : Input I) (S : Finset I),
    (∀ y, (∀ i ∈ S, x i = y i) → f x = f y) → k ≤ S.card

namespace Gate

def omitBit (d : D) : A :=
  match d.val with
  | 0 | 1 => 0
  | 2 | 3 => 2
  | 4 | 5 => 3
  | _ => 1

def addr (x : Input Index) : Input A := fun i => x (.inl i)
def slot (x : Input Index) := index (addr x)
def selected (d : D) : Finset Index :=
  insert (.inr d) ((univ.erase (omitBit d)).image Sum.inl)

theorem vector4 (x : Input A) : ![x 0,x 1,x 2,x 3] = x := by
  funext i
  have h : ∀ j : A, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h i with h0|h1|h2|h3 <;> subst i <;> rfl

private theorem vanish : ∀ a b c d v : Bool,
    index (Function.update ![a,b,c,d] (omitBit (index ![a,b,c,d])) v) =
      index ![a,b,c,d] := by decide +kernel

theorem omitted (x y : Input A)
    (h : ∀ i, i ≠ omitBit (index x) → x i = y i) : index x = index y := by
  let j := omitBit (index x)
  have e : y = Function.update x j (y j) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    simpa [Function.update_of_ne hi] using (h i hi).symm
  have a := vanish (x 0) (x 1) (x 2) (x 3) (y j)
  rw [vector4] at a
  exact (a.symm.trans (congrArg index e.symm))

theorem width_four (d : D) : (selected d).card = 4 := by
  unfold selected
  have h : (Sum.inr d : Index) ∉ (univ.erase (omitBit d)).image Sum.inl := by simp
  rw [card_insert_of_not_mem h,card_image_of_injective _ Sum.inl_injective,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def cells : Cells gate 4 where
  pins x := selected (slot x)
  width x := width_four _
  stable := by
    intro x y h
    have e : slot x = slot y := by
      apply omitted
      intro i hi
      exact h (.inl i) (mem_insert_of_mem (mem_image.mpr
        ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,rfl⟩))
    constructor
    · rw [e]
    · change x (.inr (slot x)) = y (.inr (slot y))
      rw [← e]
      exact h _ (mem_insert_self _ _)

/-- A pinned address bit set S admits every one of the listed
data indices. The finite statement checks all 16 addresses and
all 16 choices of S, with no information about the eight data bits. -/
def reachable (x keep : Input A) : Finset D :=
  ((univ : Finset (Input A)).filter fun y =>
      ∀ i, keep i = true → x i = y i).image index

set_option maxHeartbeats 3500000 in
private theorem neededTable :
    ∀ a b c d e f g h : Bool,
      4 ≤ (univ.filter fun i => (![e,f,g,h] : Input A) i = true).card +
        (reachable ![a,b,c,d] ![e,f,g,h]).card := by decide +kernel

theorem needed (x keep : Input A) :
    4 ≤ (univ.filter fun i => keep i = true).card + (reachable x keep).card := by
  have h := neededTable (x 0) (x 1) (x 2) (x 3) (keep 0) (keep 1) (keep 2) (keep 3)
  rw [vector4, vector4] at h
  exact h

theorem minimum : Lower gate 4 := by
  intro x S mono
  let u : Input A := fun i => decide ((Sum.inl i : Index) ∈ S)
  let R := univ.filter fun i => u i = true
  let T := reachable (addr x) u
  have subsetR (i) (hi : i ∈ R) : (Sum.inl i : Index) ∈ S := by
    simpa [R,u] using hi
  have subsetT (j) (hj : j ∈ T) : (Sum.inr j : Index) ∈ S := by
    by_contra hj'
    obtain ⟨a,ha,eq⟩ := mem_image.mp hj
    have hh := (mem_filter.mp ha).2
    let y (b : Bool) : Input Index := Sum.elim a
      (fun i => if i = j then b else x (.inr i))
    have same (b : Bool) : gate x = b := by
      have ag : ∀ i ∈ S, x i = y b i := by
        rintro (i|i) hi
        · exact hh i (by simp [u,hi])
        have ne : i ≠ j := fun e => hj' (e ▸ hi)
        simp [y,ne]
      rw [mono (y b) ag]
      change (if index a = j then b else x (.inr (index a))) = b
      simp [eq]
    exact Bool.false_ne_true ((same false).symm.trans (same true))
  have disj : Disjoint (R.image (Sum.inl : A → Index)) (T.image Sum.inr) := by
    rw [disjoint_left]; rintro i ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    simp at hb
  have sub : R.image Sum.inl ∪ T.image Sum.inr ⊆ S := by
    intro i hi
    rcases mem_union.mp hi with l|r
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp l; exact subsetR j hj
    obtain ⟨j,hj,rfl⟩ := mem_image.mp r; exact subsetT j hj
  have e := card_le_card sub
  rw [card_union_of_disjoint disj,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at e
  exact (needed (addr x) u).trans e

end Gate
end Direct.UniformCost
