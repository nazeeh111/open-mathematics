import Monotone.Uniform

/-! Deterministic counts for the recursive obstruction. We isolate the
assumptions about fixed children, prefix balance and paid probes. -/
namespace CubeTree.Activation

open Finset
variable {I : Type} [DecidableEq I]

/-- Read the marked member of a disjoint pair according to an address. -/
def hits (pairs : Finset I) (marked : I → Bool → Bool) (addr : Finset I) : Finset I :=
  pairs.filter (fun i => marked i (decide (i ∈ addr)))

/-- Transfer from the extremal feasible address v to the real address w.
Use ones to encode the positive case, zeros for the negative case. -/
theorem transfer (pairs : Finset I) (marked : I → Bool → Bool)
    (v w : Finset I) (common q : ℕ) (inc : w ⊆ v)
    (lo : 89*q ≤ w.card) (hi : v.card ≤ 91*q)
    (bound : 1005*q ≤ common + (hits pairs marked v).card) :
    1003*q ≤ common + (hits pairs marked w).card := by
  have sub : hits pairs marked v ⊆ hits pairs marked w ∪ (v \ w) := by
    intro i h
    obtain ⟨hp,hv⟩ := mem_filter.mp h
    by_cases hw : i ∈ w
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, by simpa [hw,inc hw] using hv⟩)
    by_cases hv' : i ∈ v
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv',hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp, by simpa [hw,hv'] using hv⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card inc
  omega

/-- A prefix with almost balanced reference answers, in which each
good fixed child has activated with the common reference value. -/
structure Prefix (q : ℕ) (bad fixed active : Finset I) (ref : I → Bool)
    (sign : Bool) : Prop where
  balance : 2 * (active.filter fun i => ref i = sign).card ≤ active.card + 2*q
  faithful : ∀ i ∈ fixed, i ∉ bad → i ∈ active ∧ ref i = sign

variable {q : ℕ} {bad fixed active : Finset I} {ref : I → Bool} {sign : Bool}

theorem activated (p : Prefix q bad fixed active ref sign) (h : bad.card ≤ q) :
    2 * fixed.card ≤ active.card + 4*q := by
  have sub : fixed ⊆ bad ∪ active.filter (fun i => ref i = sign) := by
    intro i hi
    by_cases e : i ∈ bad
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_filter.mpr (p.faithful i hi e))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := p.balance
  omega

theorem first (p : Prefix q bad fixed active ref sign)
    (h : bad.card ≤ q) (b : 1000*q ≤ fixed.card) :
    1996*q ≤ active.card := by
  have := activated p h
  omega

lemma work (s : Finset I) (cost : I → ℕ) (n : ℕ)
    (pay : ∀ i ∈ s, n ≤ cost i) :
    s.card * n ≤ ∑ i ∈ s, cost i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s no ih =>
    rw [card_insert_of_not_mem no, sum_insert no, add_mul, one_mul, add_comm]
    exact Nat.add_le_add (pay a (mem_insert_self _ _)) (ih (fun i hi => pay i (mem_insert_of_mem hi)))

/-- Work from the disjoint selected X, Z and outside-selected X positions.
The lower bound is on actual probes, including interleaved visits. -/
theorem bill (x z outside fx fz : Finset I) (cost : I → ℕ) (n : ℕ)
    (small : bad.card ≤ q)
    (px : Prefix q bad fx x ref sign) (pz : Prefix q bad fz z ref sign)
    (reqX : 1003*q ≤ fx.card) (reqZ : 88*q ≤ fz.card)
    (lost : 75*q ≤ outside.card)
    (xz : Disjoint x z) (xo : Disjoint x outside) (zo : Disjoint z outside)
    (pay : ∀ i ∈ x ∪ z ∪ outside, i ∉ bad → n ≤ cost i) :
    2240 * q * n ≤ ∑ i ∈ x ∪ z ∪ outside, cost i := by
  let s := x ∪ z ∪ outside
  have sc : s.card = x.card + z.card + outside.card := by
    dsimp [s]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨xo,zo⟩),
      card_union_of_disjoint xz]
  have := activated px small
  have := activated pz small
  have := card_sdiff_add_card_inter s bad
  have : (s ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
  have count : 2240 * q ≤ (s \ bad).card := by omega
  have actual := work (s \ bad) cost n fun i h =>
    pay i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have le : ∑ i ∈ s \ bad, cost i ≤ ∑ i ∈ s, cost i := by
    have eq := sum_sdiff (show s \ bad ⊆ s from sdiff_subset) (f:=cost)
    omega
  exact ((Nat.mul_le_mul_right n count).trans actual).trans le

end CubeTree.Activation
