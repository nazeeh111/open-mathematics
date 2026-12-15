import Direct.Draws

/-! An upper bound on the number of public tests. Encode only the
selected blocks and the masks within those blocks. -/

open Finset
open scoped Classical

namespace Direct

abbrev Tiny (X : Type) (z : ℕ) := { S : Finset X // S.card ≤ z }

theorem write_tiny {X : Type} {z : ℕ} (S : Tiny X z) :
    ∃ f : Fin z → Option X, ∀ x, x ∈ S.val ↔ ∃ i, f i = some x := by
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card S.val ≤ Fintype.card (Fin z) by simpa using S.property)
  let f := fun i => if h : ∃ s : S.val, idx s = i then some (Classical.choose h).val else none
  refine ⟨f,fun x => ⟨fun hx => ?_,?_⟩⟩
  · let s : S.val := ⟨x,hx⟩
    have h : ∃ j : S.val, idx j = idx s := ⟨s,rfl⟩
    have eq : Classical.choose h = s := idx.injective (Classical.choose_spec h)
    exact ⟨idx s,by simp only [f,dif_pos h,eq,s]⟩
  rintro ⟨i,hi⟩
  unfold f at hi
  split at hi
  · rename_i h; exact (Option.some.inj hi) ▸ (Classical.choose h).property
  contradiction

theorem tiny_count (X : Type) [Fintype X] (z : ℕ) :
    Fintype.card (Tiny X z) ≤ (Fintype.card X + 1)^z := by
  choose f hf using fun S : Tiny X z => write_tiny S
  have inj : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    ext x
    rw [hf S,h,hf T]
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using Fintype.card_le_of_injective f inj

namespace Scheme

variable {V P B L A I C : Type}
  [DecidableEq B] [DecidableEq L] [DecidableEq A]
  (G : Scheme V P B L A I) (cs : C → Clause V) (z : ℕ)

def describe (a : G.Element cs z) :
    Tiny (B × Finset (L × A)) z × Tiny C z :=
  (⟨a.val.1.image fun b => (b,slice a.val.2.2 b),card_image_le.trans a.property.1⟩,
   ⟨a.val.2.1,a.property.2.1⟩)

theorem named_mask (M : Finset (Row B L A)) (b : B) (w : L × A) :
    w ∈ slice M b ↔ (b,w) ∈ M := by
  constructor
  · intro h
    obtain ⟨⟨b',w'⟩,hm,hw⟩ := mem_image.mp h
    obtain ⟨hi,hb⟩ := mem_filter.mp hm
    change b' = b at hb
    change w' = w at hw
    exact hb ▸ hw ▸ hi
  exact fun h => mem_image.mpr ⟨(b,w),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem decode_block (a : G.Element cs z) (b : B) :
    b ∈ a.val.1 ↔ ∃ S, (b,S) ∈ (G.describe cs z a).1.val := by
  simp [describe]

theorem decode_row (a : G.Element cs z) (b : B) (w : L × A) :
    (b,w) ∈ a.val.2.2 ↔ ∃ S, (b,S) ∈ (G.describe cs z a).1.val ∧ w ∈ S := by
  constructor
  · intro h
    exact ⟨slice a.val.2.2 b, mem_image.mpr ⟨b,a.property.2.2.1 _ h,rfl⟩,
      (named_mask _ _ _).mpr h⟩
  rintro ⟨S,h,hw⟩
  obtain ⟨b',_,h'⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
  exact (named_mask _ _ _).mp hw

theorem describe_injective : Function.Injective (G.describe cs z) := by
  intro a a' h
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext (congrArg (fun p => p.2.val) h) ?_)
  · change a.val.1 = a'.val.1
    ext b
    rw [G.decode_block cs z a b, G.decode_block cs z a' b, h]
  change a.val.2.2 = a'.val.2.2
  ext ⟨b,w⟩
  rw [G.decode_row cs z a b w, G.decode_row cs z a' b w, h]

/-- The universe includes all and only impossible local tests.
The number of whole messages is absent from this bound. -/
theorem universe_size [Fintype B] [Fintype L] [Fintype A] [Fintype C]
    [Fintype (G.Element cs z)] :
    Fintype.card (G.Element cs z) ≤
      (Fintype.card B * 2^(Fintype.card L * Fintype.card A) + 1)^z *
      (Fintype.card C + 1)^z := by
  have size := Fintype.card_le_of_injective _ (G.describe_injective cs z)
  rw [Fintype.card_prod] at size
  refine size.trans (Nat.mul_le_mul ?_ (tiny_count C z))
  simpa only [Fintype.card_prod,Fintype.card_finset] using tiny_count (B × Finset (L × A)) z

end Scheme
end Direct
