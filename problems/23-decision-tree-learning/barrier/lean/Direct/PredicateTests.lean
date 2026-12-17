import Direct.JointWitness
import Direct.Universe

/-! Impossible local predicates and masks as a set-cover universe.
A row is a block, one index and one symbol. Multiple masks for the
same block are interpreted conjunctively. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints

variable {m z : ℕ} {B L A F : Type}

abbrev Entries (B L A : Type) (m : ℕ) := B → Word m → L → A
abbrev Tests (B L A F : Type) (z : ℕ) := Tiny (B × Finset (L × A)) z × Tiny F z

def allowed (row : Entries B L A m) (M : Finset (Row B L A)) (b : B)
    (x : Word m) := ∀ j, (b,j,row b x j) ∈ M

def Impossible (row : Entries B L A m) (pred : F → Word m → Prop) (z : ℕ)
    (q : Tests B L A F z) :=
  ¬ ∃ x, (∀ u ∈ q.1.val, ∀ j, (j,row u.1 x j) ∈ u.2) ∧ ∀ c ∈ q.2.val, pred c x

abbrev Element (row : Entries B L A m) (pred : F → Word m → Prop) (z : ℕ) :=
  {q // Impossible row pred z q}

variable (row : Entries B L A m) (pred : F → Word m → Prop)

theorem count [Fintype B] [Fintype L] [Fintype A] [Fintype F] (z : ℕ) :
    Fintype.card (Element row pred z) ≤
      (Fintype.card B * 2^(Fintype.card L*Fintype.card A) + 1)^z *
      (Fintype.card F+1)^z := by
  have h := Fintype.card_le_of_injective (fun a : Element row pred z => a.val)
    Subtype.val_injective
  rw [Fintype.card_prod] at h
  refine h.trans (Nat.mul_le_mul ?_ (tiny_count F z))
  simpa only [Fintype.card_prod,Fintype.card_finset] using tiny_count (B × Finset (L × A)) z

variable [Fintype B] [Fintype L] [Fintype A] [DecidableEq B] [DecidableEq L] [DecidableEq A]

def members (z : ℕ) (e : Element row pred z) : Finset (Row B L A) :=
  univ.filter fun r => ∃ u ∈ e.val.1.val, r.1 = u.1 ∧ r.2 ∉ u.2

theorem complete (z : ℕ) (sat : ∃ x, ∀ i, pred i x) :
    ∃ R : Finset (Row B L A), R.card ≤ Fintype.card B * Fintype.card L ∧
      ∀ e, ∃ r ∈ R, r ∈ members row pred z e := by
  obtain ⟨x,good⟩ := sat
  let f := fun p : B × L => (p.1,p.2,row p.1 x p.2)
  refine ⟨univ.image f,?_,?_⟩
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_prod])
  intro e
  by_contra! bad
  apply e.property
  refine ⟨x,?_,fun c _ => good c⟩
  intro u hu j
  by_contra no
  exact bad (f (u.1,j)) (mem_image_of_mem _ (mem_univ _))
    (mem_filter.mpr ⟨mem_univ _,u,hu,rfl,no⟩)

theorem frequency (e : Element row pred z) :
    (members row pred z e).card ≤ z * (Fintype.card L * Fintype.card A) := by
  let S := e.val.1.val.image Prod.fst
  have sub : members row pred z e ⊆ S ×ˢ (univ : Finset (L × A)) := by
    intro r hr
    obtain ⟨u,hu,same,_⟩ := (mem_filter.mp hr).2
    exact mem_product.mpr ⟨mem_image.mpr ⟨u,hu,same.symm⟩,mem_univ _⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_univ,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (card_image_le.trans e.val.1.property)

theorem passes (M : Finset (Row B L A)) (cover : ∀ e, ∃ r ∈ M, r ∈ members row pred z e)
    (S : Finset B) (D : Finset F) (small : S.card ≤ z) (few : D.card ≤ z) :
    ∃ x, Pass (allowed row M) S x ∧ ∀ c ∈ D, pred c x := by
  let mask := fun i => (i,Scheme.slice M i)
  let q : Tests B L A F z := (⟨S.image mask,card_image_le.trans small⟩,⟨D,few⟩)
  by_contra no
  have impossible : Impossible row pred z q := by
    rintro ⟨x,words,check⟩
    exact no ⟨x,fun b hb j => (Scheme.named_mask M b _).mp
      (words (mask b) (mem_image_of_mem _ hb) j),check⟩
  obtain ⟨⟨b,p⟩,inM,covers⟩ := cover ⟨q,impossible⟩
  obtain ⟨u,hu,eq,miss⟩ := (mem_filter.mp covers).2
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  change b = v at eq
  subst v
  exact miss ((Scheme.named_mask _ _ _).mpr inM)

end Direct.Constraints
