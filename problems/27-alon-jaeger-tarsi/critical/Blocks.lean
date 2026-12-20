import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-!
Counting incidences in two families of blocks, each with no repeated
pair. In the geometric application the vertices are the sixteen labels
outside a fixed line. The first family consists of the outside parts of
lines meeting it, the second consists of lines skew to it.
-/
namespace AJT.Critical
open Finset

variable {V L K G I : Type} [Fintype V] [Fintype L] [Fintype K] [Fintype I]
  [DecidableEq V] [DecidableEq G] [DecidableEq I]

def degree (f : L → Finset V) (x : V) := (univ.filter fun l => x ∈ f l).card

def uniquePairs (f : L → Finset V) : Prop :=
  ∀ l r x y, x ≠ y → x ∈ f l → y ∈ f l → x ∈ f r → y ∈ f r → l = r

def ordered (p : V → G) :=
  ∑ x, (univ.filter fun y => p x = p y ∧ x ≠ y).card

def mass (p : V → G) (a : G) := (univ.filter fun x => p x = a).card

theorem total (f : L → Finset V) :
    ∑ x, degree f x = ∑ l, (f l).card := by
  simp only [degree, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter]
  simp

/-- Bound the number of meetings using ordered pairs of vertices
in a common fibre of p. -/
theorem meetings (p : V → G) (f : L → Finset V) (unique : uniquePairs f)
    (mate : ∀ l x, x ∈ f l → ∃ y ∈ f l, p x = p y ∧ x ≠ y) :
    ∑ x, degree f x ≤ ordered p := by
  classical
  refine sum_le_sum fun x _ => ?_
  let s := univ.filter fun l => x ∈ f l
  have pick (l : L) (h : l ∈ s) := mate l x (mem_filter.mp h).2
  let g (l : L) := if h : l ∈ s then (pick l h).choose else x
  have h (l : L) (hl : l ∈ s) :
      g l ∈ f l ∧ p x = p (g l) ∧ x ≠ g l := by
    simp only [g, dif_pos hl]
    exact (pick l hl).choose_spec
  refine card_le_card_of_injOn g (fun l hl =>
    mem_filter.mpr ⟨mem_univ _, (h l hl).2⟩) ?_
  intro l hl r hr eq
  exact unique l r x (g l) (h l hl).2.2 (mem_filter.mp hl).2 (h l hl).1
    (mem_filter.mp hr).2 (eq.symm ▸ (h r hr).1)

omit [DecidableEq V] in
/-- For each class of skew lines choose any two distinct colours
present throughout that class. The two least populated colours give
the minimum of the three products used in the paper. -/
theorem skewBound (p : V → G) (f : K → Finset V) (unique : uniquePairs f)
    (tag : K → I) (a b : I → G) (apart : ∀ i, a i ≠ b i)
    (hit : ∀ l, ∃ x ∈ f l, ∃ y ∈ f l, p x = a (tag l) ∧ p y = b (tag l)) :
    Fintype.card K ≤ ∑ i, mass p (a i) * mass p (b i) := by
  classical
  let x (l : K) := (hit l).choose
  let y (l : K) := (hit l).choose_spec.2.choose
  have hx (l : K) : x l ∈ f l := (hit l).choose_spec.1
  have hy (l : K) : y l ∈ f l := (hit l).choose_spec.2.choose_spec.1
  have values (l : K) : p (x l) = a (tag l) ∧ p (y l) = b (tag l) :=
    (hit l).choose_spec.2.choose_spec.2
  have ne (l : K) : x l ≠ y l := by
    intro e
    exact apart _ ((values l).1.symm.trans ((congrArg p e).trans (values l).2))
  rw [← card_univ, card_eq_sum_card_fiberwise (f := tag) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_le_sum fun i _ => ?_
  unfold mass
  rw [← card_product]
  refine card_le_card_of_injOn (fun l => (x l,y l)) ?_ ?_
  · intro l hl
    have e := (mem_filter.mp hl).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (values l).1.trans (congrArg a e)⟩,
      mem_filter.mpr ⟨mem_univ _, (values l).2.trans (congrArg b e)⟩⟩
  · intro l hl r hr eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    exact unique l r (x l) (y l) (ne l) (hx l) (hy l)
      (e₁.symm ▸ hx r) (e₂.symm ▸ hy r)

/-- Lines meeting a fixed block in at most one point, with at least
two other lines through each of its points. -/
theorem boundary (contact : L → Finset V)
    (meet : ∀ l, (contact l).card ≤ 1)
    (enough : ∀ x, 2 ≤ degree contact x) :
    2 * Fintype.card V ≤ Fintype.card L := by
  have lo : Fintype.card V * 2 ≤ ∑ x, degree contact x := by
    rw [← card_univ, ← sum_const_nat (f := fun _ : V => 2) (fun _ _ => rfl)]
    exact sum_le_sum fun x _ => enough x
  rw [total] at lo
  have hi : (∑ l, (contact l).card) ≤ Fintype.card L := by
    rw [← card_univ, card_eq_sum_ones]
    exact sum_le_sum fun l _ => meet l
  omega

theorem incidence (p : V → G) (m : L → Finset V) (s : K → Finset V)
    (um : uniquePairs m) (us : uniquePairs s)
    (mate : ∀ l x, x ∈ m l → ∃ y ∈ m l, p x = p y ∧ x ≠ y)
    (tag : K → I) (a b : I → G) (apart : ∀ i, a i ≠ b i)
    (hit : ∀ l, ∃ x ∈ s l, ∃ y ∈ s l, p x = a (tag l) ∧ p y = b (tag l))
    (minimum : ∀ x, 3 ≤ degree m x + degree s x)
    (two : ∀ l, 2 ≤ (m l).card) (three : ∀ l, (s l).card = 3) :
    2 * Fintype.card L ≤ ordered p ∧
    3 * Fintype.card V ≤ ordered p + 3 * ∑ i, mass p (a i) * mass p (b i) := by
  have hm := meetings p m um mate
  have hs := skewBound p s us tag a b apart hit
  have cm : Fintype.card L * 2 ≤ ∑ x, degree m x := by
    rw [total, ← card_univ, ← sum_const_nat (f := fun _ : L => 2) (fun _ _ => rfl)]
    exact sum_le_sum fun l _ => two l
  have cs : ∑ x, degree s x = Fintype.card K * 3 := by
    rw [total, ← card_univ]
    exact sum_const_nat (fun l _ => three l)
  have all : Fintype.card V * 3 ≤ ∑ x, (degree m x + degree s x) := by
    rw [← card_univ, ← sum_const_nat (f := fun _ : V => 3) (fun _ _ => rfl)]
    exact sum_le_sum fun x _ => minimum x
  rw [sum_add_distrib] at all
  omega

#print axioms total
#print axioms meetings
#print axioms skewBound
#print axioms boundary
#print axioms incidence
end AJT.Critical
