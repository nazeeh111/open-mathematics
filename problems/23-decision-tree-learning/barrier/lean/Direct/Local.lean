import Direct.Clauses

/-!
A single short test suffices to rule out all messages at once.
Repairs select actual surviving code bits. Each path is recorded by
the small set of blocks enforcing its endpoint equality.
-/

open Finset
open scoped BigOperators

namespace Direct

variable {V P B C J : Type}

def Pass (allow : B → (V → Bit) → Prop) (S : Finset B) (x : V → Bit) : Prop :=
  ∀ b ∈ S, allow b x

theorem Pass.mono {allow : B → (V → Bit) → Prop} {S T : Finset B}
    {x : V → Bit} (p : Pass allow S x) (h : T ⊆ S) : Pass allow T x :=
  fun i hi => p i (h hi)

variable [DecidableEq J] [Fintype J] [DecidableEq B]

/-- Replacing each surviving coordinate by a center yields an
ordinary linear form. Repeated uses of one center are counted in the binary field. -/
def assigned (R : Finset P) (f : P → J) (j : J) : Bit :=
  ∑ i ∈ R, if j = f i then (1 : Bit) else 0


theorem assigned_eval (R : Finset P) (f : P → J) (y : J → Bit) :
    (∑ j, assigned R f j * y j) = ∑ i ∈ R, y (f i) := by
  simp only [assigned, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- A repair for one message bit and paths for its input bits
give a short block witness to the value of that bit. -/
theorem local_value (allow : B → (V → Bit) → Prop) (E : (V → Bit) → P → Bit)
    (center : J → P) (rep : P → J) (v : V) (R : Finset P) {l t : ℕ}
    (repair : ∀ x, x v = ∑ i ∈ R, E x i)
    (short : R.card ≤ l)
    (path : ∀ i ∈ R, ∃ S : Finset B, S.card ≤ t ∧
      ∀ x, Pass allow S x → E x i = E x (center (rep i))) :
    ∃ S : Finset B, S.card ≤ l*t ∧ ∀ x, Pass allow S x →
      x v = ∑ j, assigned R rep j * E x (center j) := by
  classical
  choose! edges size equal using path
  refine ⟨R.biUnion edges, (card_biUnion_le_card_mul R edges t size).trans (Nat.mul_le_mul_right t short), ?_⟩
  intro x hx
  rw [repair x, assigned_eval R rep (fun j => E x (center j))]
  exact sum_congr rfl fun i hi => equal i hi x (hx.mono (subset_biUnion_of_mem edges hi))

/-- A joint linear extension for the selected clauses and blocks
would yield a center vector satisfying all selected clauses. -/
theorem local_conflict [Fintype C] (cs : C → Clause V)
    (allow : B → (V → Bit) → Prop) (E : (V → Bit) → P → Bit)
    (center : J → P) (rep : P → J) (R : V → Finset P) {l t : ℕ}
    (unsat : ¬ ∃ y, ∀ c, Sat (cs c) (forms (fun v => assigned (R v) rep) y))
    (repair : ∀ v x, x v = ∑ i ∈ R v, E x i) (short : ∀ v, (R v).card ≤ l)
    (path : ∀ v, ∀ i ∈ R v, ∃ S : Finset B, S.card ≤ t ∧
      ∀ x, Pass allow S x → E x i = E x (center (rep i))) :
    ∃ (S : Finset B) (D : Finset C), S.card ≤ (Fintype.card J + 1)^3 * (3*(l*t)) ∧
      D.card ≤ (Fintype.card J + 1)^3 ∧
      ¬ ∃ x, Pass allow S x ∧ ∀ c ∈ D, Sat (cs c) x := by
  classical
  let L := fun v => assigned (R v) rep
  obtain ⟨D, dsmall, dhit⟩ := basis_clauses cs L unsat
  choose use usize force using fun v => local_value allow E center rep v (R v) (repair v) (short v) (path v)
  let blocks := fun c => use (cs c).1.1 ∪ use (cs c).2.1.1 ∪ use (cs c).2.2.1
  have each : ∀ c ∈ D, (blocks c).card ≤ 3*(l*t) := by
    intro c _
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) (usize (cs c).2.2.1)).trans
    have ha := usize (cs c).1.1
    have hb := usize (cs c).2.1.1
    omega
  refine ⟨D.biUnion blocks, D, (card_biUnion_le_card_mul D blocks _ each).trans (Nat.mul_le_mul_right _ dsmall), dsmall, ?_⟩
  rintro ⟨x,hx,ok⟩
  let y := fun j => E x (center j)
  obtain ⟨c, mem, fail⟩ := dhit y
  have hblocks := hx.mono (subset_biUnion_of_mem blocks mem)
  have hvar : ∀ v, use v ⊆ blocks c → x v = forms L y v := by
    intro v hv
    exact force v x (hblocks.mono hv)
  have ha := hvar (cs c).1.1 (subset_union_left.trans subset_union_left)
  have hb := hvar (cs c).2.1.1 (subset_union_right.trans subset_union_left)
  have hd := hvar (cs c).2.2.1 subset_union_right
  apply fail
  have hs := ok c mem
  simpa only [Sat, ha, hb, hd] using hs

end Direct
