import Monotone.MarkerKey

/-! Passing from supports of arbitrary size to the assumed local
overlap condition on sets of exactly a+1 inputs. -/
namespace CubeTree.Marker
open Finset Rule

variable {I : Type} [DecidableEq I] {J P Q K L U V : Finset I}
  {a : ℕ}

omit [DecidableEq I] in
/-- With C(P) equal to the union of the data supports containing P,
weakening the requirement cannot shrink C(P). -/
theorem reverse (C : Finset I → Finset I) (S : Word I → Finset I)
    (spec : ∀ P i, i ∈ C P ↔ ∃ x, P ⊆ S x ∧ i ∈ S x)
    (sub : P ⊆ Q) : C Q ⊆ C P := by
  intro i hi
  obtain ⟨x, big, hit⟩ := (spec Q i).mp hi
  exact (spec P i).mpr ⟨x,sub.trans big,hit⟩

/-- Choose any a+1 positions P0 of the fixed first marker P.
One bounded set V for P0 contains every nearby second marker Q. -/
theorem nearby (C : Finset I → Finset I) (anti : Antitone C)
    {P0 : Finset I} (small : P0 ⊆ P) (size : a+1 ≤ Q.card)
    (near : a < (C P ∩ C Q).card)
    (cover : ∀ R ⊆ Q, R.card = a+1 → a < (C P0 ∩ C R).card → R ⊆ V) :
    Q ⊆ V := by
  intro i hi
  obtain ⟨R,one,sub,amount⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    (by simp : ({i} : Finset I).card ≤ a+1) size
  have both : C P ∩ C Q ⊆ C P0 ∩ C R :=
    inter_subset_inter (anti small) (anti sub)
  exact cover R sub amount (lt_of_lt_of_le near (card_le_card both))
    (one (mem_singleton_self _))

/-- A small intersection of the two unions rules out an address
supporting both markers. -/
theorem apart (S : Word I → Finset I)
    (left : ∀ z, P ⊆ S z → S z ⊆ U)
    (right : ∀ z, Q ⊆ S z → S z ⊆ V)
    (large : a < P.card) (far : (U ∩ V).card ≤ a) :
    ∀ z, P ⊆ S z → Q ⊆ S z → False := by
  intro z hp hq
  have inside : P ⊆ U ∩ V :=
    hp.trans (subset_inter (left z hp) (right z hq))
  exact (not_le_of_gt large) ((card_le_card inside).trans far)

/-- Combined statement. For a far pure pair any allowed choice from
the actual opposing pins contains at least one control. -/
theorem hit {f g h : Word I → Prop} {x y : Word I} {S : Word I → Finset I}
    {chosen : Finset I}
    (pureP : Disjoint J P) (pureQ : Disjoint J Q)
    (liveP : ∀ i ∈ P, Live g i) (liveQ : ∀ i ∈ Q, Live h i)
    (rule : ∀ z u v, Agree J u z → Agree J v z → Agree (S z) u v → (f u ↔ f v))
    (stable : ∀ z u, Agree J u z → S u = S z)
    (keyP : Forces f g P K x) (keyQ : Forces f h Q L y)
    (minP : ∀ i ∈ K, ¬ Forces f g P (K.erase i) x)
    (minQ : ∀ i ∈ L, ¬ Forces f h Q (L.erase i) y)
    (left : ∀ z, P ⊆ S z → S z ⊆ U)
    (right : ∀ z, Q ⊆ S z → S z ⊆ V)
    (large : a < P.card) (far : (U ∩ V).card ≤ a)
    (sub : chosen ⊆ Conflict K L x y)
    (num : chosen.card = min (a+1) (Conflict K L x y).card) :
    ∃ i ∈ chosen, i ∈ J :=
  keep (local_key pureP liveP rule left keyP minP)
    (local_key pureQ liveQ rule right keyQ minQ) far
    (opposing pureP pureQ liveP liveQ rule stable keyP keyQ
      (apart S left right large far)) sub num

end CubeTree.Marker
