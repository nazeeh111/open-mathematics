import Direct.Local

/-! Local tests, the row incidence relation, and conversion of a short
unsatisfiability certificate to a missed universe element. -/

open Finset

namespace Direct

abbrev Row (B L A : Type) := B × L × A
abbrev Test (B L A C : Type) := Finset B × Finset C × Finset (Row B L A)

variable {V P B L A C J : Type}

/-- The table is shared by all blocks. Repeated code coordinates are allowed. -/
structure Scheme (V P B L A I : Type) where
  code : (V → Bit) → P → Bit
  point : B → I → P
  table : (I → Bit) → L → A

namespace Scheme

variable {I : Type} (G : Scheme V P B L A I)

def word (b : B) (x : V → Bit) : I → Bit := fun i => G.code x (G.point b i)

def row (x : V → Bit) (p : B × L) : Row B L A :=
  (p.1, p.2, G.table (G.word p.1 x) p.2)

def allows (M : Finset (Row B L A)) (b : B) (x : V → Bit) : Prop :=
  ∀ i, G.row x (b, i) ∈ M

/-- One message must meet the tests jointly, even when only a few
blocks are specified. Outside the named blocks the mask is empty. -/
def Impossible (cs : C → Clause V) (z : ℕ) (a : Test B L A C) : Prop :=
  a.1.card ≤ z ∧ a.2.1.card ≤ z ∧ (∀ r ∈ a.2.2, r.1 ∈ a.1) ∧
    ¬ ∃ x, Pass (G.allows a.2.2) a.1 x ∧ ∀ c ∈ a.2.1, Sat (cs c) x

abbrev Element (cs : C → Clause V) (z : ℕ) := {a // G.Impossible cs z a}

variable [Fintype B] [Fintype L] [Fintype A]
    [DecidableEq B] [DecidableEq L] [DecidableEq A]

def incidence (cs : C → Clause V) (z : ℕ) (a : G.Element cs z) : Finset (Row B L A) :=
  univ.filter fun r => r.1 ∈ a.val.1 ∧ r ∉ a.val.2.2

/-- Every satisfying assignment gives a cover of size at most blocks
times positions. This direction needs no quality conditions on the code. -/
theorem complete (cs : C → Clause V) (z : ℕ)
    (sat : ∃ x, ∀ c, Sat (cs c) x) :
    ∃ R : Finset (Row B L A), R.card ≤ Fintype.card B * Fintype.card L ∧
      ∀ a, ∃ r ∈ R, r ∈ G.incidence cs z a := by
  obtain ⟨x, hx⟩ := sat
  refine ⟨univ.image (G.row x), ?_, ?_⟩
  · simpa [Fintype.card_prod] using (card_image_le (s := univ) (f := G.row x))
  intro a
  by_contra h
  push_neg at h
  apply a.property.2.2.2
  refine ⟨x, ?_, fun c _ => hx c⟩
  intro b hb i
  by_contra hn
  apply h (G.row x (b,i)) (mem_image_of_mem _ (mem_univ _))
  exact mem_filter.mpr ⟨mem_univ _, hb, hn⟩

/-- A conflicting set of blocks and clauses yields a missed element by
restricting the chosen mask to precisely these blocks. -/
theorem missed (cs : C → Clause V) {z : ℕ}
    (M : Finset (Row B L A)) (S : Finset B) (D : Finset C)
    (bs : S.card ≤ z) (ds : D.card ≤ z)
    (bad : ¬ ∃ x, Pass (G.allows M) S x ∧ ∀ c ∈ D, Sat (cs c) x) :
    ∃ a, ∀ r ∈ M, r ∉ G.incidence cs z a := by
  let t : Test B L A C := (S, D, M.filter (fun r => r.1 ∈ S))
  have ht : G.Impossible cs z t := by
    refine ⟨bs, ds, fun r hr => (mem_filter.mp hr).2, ?_⟩
    rintro ⟨x, hx, hd⟩
    exact bad ⟨x, fun b hb i => (mem_filter.mp (hx b hb i)).1, hd⟩
  refine ⟨⟨t,ht⟩, ?_⟩
  intro r hr h
  obtain ⟨_, hin, hout⟩ := mem_filter.mp h
  exact hout (mem_filter.mpr ⟨hr, hin⟩)

/-- Every incident row names one of the blocks in this test. -/
theorem frequency (cs : C → Clause V) (z : ℕ) (a : G.Element cs z) :
    (G.incidence cs z a).card ≤ z * (Fintype.card L * Fintype.card A) := by
  have h : G.incidence cs z a ⊆ a.val.1 ×ˢ (univ : Finset (L × A)) := fun r hr => mem_product.mpr ⟨(mem_filter.mp hr).2.1, mem_univ _⟩
  apply (card_le_card h).trans
  rw [card_product, card_univ, Fintype.card_prod]
  exact Nat.mul_le_mul_right _ a.property.1

/-- From any cover and short repair paths, some center assignment
decodes to an actual satisfying assignment. No consistency of arbitrary
center assignments with codewords is needed. -/
theorem decode [Fintype C] [Fintype J] [DecidableEq J]
    (cs : C → Clause V) {z l t : ℕ} (M : Finset (Row B L A))
    (cover : ∀ a, ∃ r ∈ M, r ∈ G.incidence cs z a)
    (center : J → P) (rep : P → J) (R : V → Finset P)
    (repair : ∀ v x, x v = ∑ i ∈ R v, G.code x i) (short : ∀ v, (R v).card ≤ l)
    (path : ∀ v, ∀ i ∈ R v, ∃ S : Finset B, S.card ≤ t ∧
      ∀ x, Pass (G.allows M) S x → G.code x i = G.code x (center (rep i)))
    (roomB : (Fintype.card J + 1)^3 * (3*(l*t)) ≤ z)
    (roomC : (Fintype.card J + 1)^3 ≤ z) :
    ∃ y, ∀ c, Sat (cs c) (forms (fun v => assigned (R v) rep) y) := by
  by_contra bad
  obtain ⟨S,D,bs,ds,fail⟩ := local_conflict cs (G.allows M) G.code center rep R bad repair short path
  obtain ⟨a,ha⟩ := G.missed cs M S D (bs.trans roomB) (ds.trans roomC) fail
  obtain ⟨r,hr,hin⟩ := cover a
  exact ha r hr hin

end Scheme
end Direct
