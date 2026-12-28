import Direct.ProbeDecode
import Mathlib.Combinatorics.Hall.Finite

/-! Each named line retains half its slots. The union of all
witnesses is chosen first. Only then do we choose representatives
in different bins across the whole test. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.SlotsTest

variable {W S B : Type} [DecidableEq W] [DecidableEq B] {d g : ℕ}
    (slots : W → Finset S) (bin : S → B)

/-- The finite expansion condition sampled before the graph. -/
def Enough (d g : ℕ) :=
  ∀ L : Finset W, L.card ≤ g →
    L.card*d ≤ (L.biUnion (fun w => (slots w).image bin)).card

def Retained (L : Finset W) (d : ℕ) (pick : L × Fin d → S) : Prop :=
  (∀ i, pick i ∈ slots i.1.val) ∧ Function.Injective (bin ∘ pick)

theorem reserve (condition : Enough slots bin d g)
    (L : Finset W) (size : L.card ≤ g) :
    ∃ pick, Retained slots bin L d pick := by
  let family := fun i : L × Fin d => (slots i.1.val).image bin
  have hall : ∀ T : Finset (L × Fin d), T.card ≤ (T.biUnion family).card := by
    intro T
    let J := T.image (fun i => i.1.val)
    have sub : J ⊆ L := by
      intro w hw; obtain ⟨i,_,rfl⟩ := mem_image.mp hw; exact i.1.property
    have quota : T.card ≤ J.card*d := by
      let f := fun i : L × Fin d => (i.1.val,i.2)
      have inj : Function.Injective f := by
        rintro ⟨x,j⟩ ⟨y,k⟩ eq; exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
      have paid : T.image f ⊆ J ×ˢ (univ : Finset (Fin d)) := by
        intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_product.mpr ⟨mem_image_of_mem _ hj,mem_univ _⟩
      simpa [card_image_of_injective _ inj] using card_le_card paid
    apply quota.trans
    apply (condition J ((card_le_card sub).trans size)).trans
    apply card_le_card
    intro z hz
    obtain ⟨w,hw,mem⟩ := mem_biUnion.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨i,hi,mem⟩
  obtain ⟨tag,unique,lands⟩ := (all_card_le_biUnion_card_iff_existsInjective' family).mp hall
  choose pick mem eq using (fun i => mem_image.mp (lands i))
  refine ⟨pick,mem,?_⟩
  intro i j hit
  apply unique
  exact (eq i).symm.trans (hit.trans (eq j))

open Direct.Probe

variable {M Y J : Type} {h f q c : ℕ}
    (line : W → S → M → Y) (extra : J → M → Y) (read : M → Assignment h)

structure Masks (W S J Y : Type) where
  lines : W → Finset (S × Y)
  slots : Finset (J × Y)

/-- At least d positions in the mask. Here d is half the line length. -/
def passesLine (C : Masks W S J Y) (d : ℕ) (w : W) (x : M) : Prop :=
  d ≤ ((slots w).filter fun i => (i,line w i x) ∈ C.lines w).card

/-- Only the slots picked for this joint test must be met. -/
def Possible (D : Masks W S J Y) (L : Finset W)
    (pick : L × Fin d → S) (T : Finset J) (A : Finset (Edge h)) : Prop :=
  ∃ m, (∀ i, (pick i,line i.1.val (pick i) m) ∈ D.lines i.1.val) ∧
    (∀ j ∈ T, (j,extra j m) ∈ D.slots) ∧ ∀ z ∈ A, avoids (read m) z

def Covered (C : Masks W S J Y) (G : Graph h) (d f g q c : ℕ) : Prop :=
  ∀ L : Finset W, L.Nonempty → L.card ≤ f → ∀ pick : L × Fin d → S,
    Retained slots bin L d pick → ∀ T : Finset J, T.card ≤ g →
    ∀ A : Finset (Edge h), A.card ≤ q → (∀ z ∈ A, z.1.1 < z.2.1 ∧ G z = false) →
    ∀ D : Masks W S J Y, (∀ j ∈ L, (D.lines j).card ≤ c) →
    ¬ Possible line extra read D L pick T A →
    (∃ i, ∃ y, (pick i,y) ∈ C.lines i.1.val ∧ (pick i,y) ∉ D.lines i.1.val) ∨
    (∃ j ∈ T, ∃ y, (j,y) ∈ C.slots ∧ (j,y) ∉ D.slots)

omit [DecidableEq B] [DecidableEq W] in
theorem of_clique [Fintype J] (G : Graph h) (m : M) (sol : Clique G (read m)) :
    Covered slots bin line extra read
      ⟨fun w => (slots w).image (fun j => (j,line w j m)), univ.image (fun j => (j,extra j m))⟩
      G d f g q c := by
  intro L _ _ pick retained T _ A _ active D _ impossible
  by_contra! missed
  apply impossible
  refine ⟨m,?_,?_,?_⟩
  · exact fun i => missed.1 i _ (mem_image.mpr ⟨pick i,retained.1 i,rfl⟩)
  · exact fun i hi => missed.2 i hi _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ mem lt ⟨e₁,e₂⟩
  have no := (active _ mem).2
  change (read m) i = x at e₁
  change (read m) j = y at e₂
  subst x y
  exact Bool.noConfusion ((sol i j lt).symm.trans no)

omit [DecidableEq B] [DecidableEq W] in
theorem half (C : Masks W S J Y) (L : Finset W) (pick : L × Fin d → S)
    (retained : Retained slots bin L d pick) (x : M)
    (all : ∀ i, (pick i,line i.1.val (pick i) x) ∈ C.lines i.1.val)
    (w : W) (mem : w ∈ L) : passesLine slots line C d w x := by
  let j := fun i : Fin d => ((⟨w,mem⟩ : L),i)
  let s := fun i => pick (j i)
  have inj : Function.Injective s := by
    intro i k eq
    have same : j i = j k := retained.2 (congrArg bin eq)
    exact congrArg Prod.snd same
  unfold passesLine
  rw [← Fintype.card_fin d,← card_univ,← card_image_of_injective _ inj]
  apply card_le_card
  intro i hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨retained.1 (j i),all (j i)⟩

theorem extension [Nonempty W] (C : Masks W S J Y) (G : Graph h)
    (good : Enough slots bin d f) (someLine : 0 < f)
    (light : ∀ j, (C.lines j).card ≤ c)
    (cover : Covered slots bin line extra read C G d f g q c) :
    Extends G read (passesLine slots line C d)
      (fun i m => (i,extra i m) ∈ C.slots) f g q := by
  intro L small T cost A few absent
  have add : ∃ L' : Finset W, L ⊆ L' ∧ L'.Nonempty ∧ L'.card ≤ f := by
    obtain empty | nonempty := L.eq_empty_or_nonempty
    · exact ⟨{Classical.arbitrary W},by simp [empty],singleton_nonempty _,by simpa⟩
    exact ⟨L,Subset.rfl,nonempty,small⟩
  obtain ⟨U,sub,yes,price⟩ := add
  obtain ⟨pick,retained⟩ := reserve slots bin good U price
  let R := A.filter fun z => z.1.1 < z.2.1
  have ok : ∀ z ∈ R, z.1.1 < z.2.1 ∧ G z = false := fun z hz =>
    ⟨(mem_filter.mp hz).2,absent z (mem_filter.mp hz).1⟩
  have witness : Possible line extra read C U pick T R := by
    by_contra fail
    have hit := cover U yes price pick retained T cost R ((card_filter_le _ _).trans few) ok C
      (fun j _ => light j) fail
    simp at hit
  obtain ⟨x,meet,more,edge⟩ := witness
  refine ⟨x,?_,more,fun z hz ord => edge z (mem_filter.mpr ⟨hz,ord⟩) ord⟩
  intro w hw
  exact half slots bin line C U pick retained x meet w (sub hw)

end Direct.SlotsTest
