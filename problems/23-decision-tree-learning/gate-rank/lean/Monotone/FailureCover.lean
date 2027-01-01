import Monotone.PairLift

/-! A selected failed row consists of one low pair and a set of high
positions. No disjointness between these high sets is required. -/
namespace CubeTree.PairLift
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def initial (t : Test I J) := erase (fun _ _ => false) ∅ t

def forces (t : Test I J) (R : J → Finset I) : Prop :=
  ∀ (j : J) (x : I → Bool) (y : Pairs J), (∀ i ∈ R j, x i = true) →
    y j false = true → y j true = true → run x y t = true

theorem exact_high (t : Test I J) (g : (I → Bool) → Bool)
    (reduces : ∀ x y, closedPairs y → run x y t = g x)
    (x : I → Bool) : (play x (initial t)).v = g x := by
  have h := sound t (fun _ _ => false) ∅ x (by simp [closedPairs])
  rw [← reduces x _ h.shut]
  exact (h.correct x _ (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- Change the untested positions of a row, keeping the rest of
a zero transcript. Exactness rules out an untouched row. -/
theorem touched (t : Test I J) (R : J → Finset I) (ok : forces t R)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (j : J) (miss : j ∉ (play x (initial t)).seen) :
    ∃ i ∈ (play x (initial t)).asked, i ∈ R j := by
  let L := play x (initial t)
  have h : Sound t (fun _ _ => false) ∅ x L :=
    sound t _ _ x (by simp [closedPairs])
  by_contra! no
  let u : I → Bool := fun i => if i ∈ R j then true else x i
  let z : Pairs J := fun k => if k = j then fun _ => true else L.assignment k
  have agree (i : I) (hi : i ∈ L.asked) : u i = x i := by simp [u,no i hi]
  have same (k : J) (hk : k ∈ L.seen) : z k = L.assignment k := by
    have ne : k ≠ j := fun eq => miss (eq ▸ hk)
    simp [z,ne]
  have on := ok j u z (fun i hi => by simp [u,hi]) (by simp [z]) (by simp [z])
  exact Bool.noConfusion (on.symm.trans ((h.correct u z agree same).trans off))

theorem selected (t : Test I J) (R : J → Finset I) (ok : forces t R)
    (A : Finset J) (D : ℕ) (occ : ∀ i, (A.filter fun j => i ∈ R j).card ≤ D)
    (x : I → Bool) (off : (play x (initial t)).v = false) :
    let L := play x (initial t)
    A.card ≤ L.seen.card + D * L.asked.card := by
  let L := play x (initial t)
  let col := fun i => A.filter fun j => i ∈ R j
  have sub : A ⊆ L.seen ∪ L.asked.biUnion col := by
    intro j hj
    by_cases h : j ∈ L.seen
    · exact mem_union_left _ h
    obtain ⟨i,hi,hit⟩ := touched t R ok x off j h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hit⟩⟩)
  have upper : (L.asked.biUnion col).card ≤ D * L.asked.card := by
    calc
      _ ≤ ∑ i ∈ L.asked, (col i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L.asked, D := sum_le_sum fun i _ => occ i
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left upper _))

theorem account (w : I → ℕ) (pos : ∀ i, 1 ≤ w i)
    (P U : Finset I) (sub : P ⊆ U) :
    (∑ i ∈ P, w i) + (U.card-P.card) ≤ ∑ i ∈ U, w i := by
  have h := sum_le_sum (s := U \ P) (fun i _ => pos i)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have hu : U ⊆ (U \ P) ∪ P := by
    intro i hi
    by_cases a : i ∈ P
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,a⟩)
  have hc := (card_le_card hu).trans (card_union_le _ _)
  have b : U.card - P.card ≤ ∑ i ∈ U \ P, w i := by omega
  exact (Nat.add_le_add_left b _).trans_eq (by
    rw [Nat.add_comm,sum_sdiff sub])

/-- A zero path can lose any subset of its high probes during
pruning. The price of each omitted probe still pays for its rows. -/
theorem reserve (t : Test I J) (R : J → Finset I) (ok : forces t R)
    (A : Finset J) (D : ℕ) (d : 1 ≤ D)
    (occ : ∀ i, (A.filter fun j => i ∈ R j).card ≤ D)
    (x : I → Bool) (off : (play x (initial t)).v = false)
    (w : I → ℕ) (pos : ∀ i, 1 ≤ w i)
    (P : Finset I) (sub : P ⊆ (play x (initial t)).asked) :
    A.card ≤ D * ((worst w t - ∑ i ∈ P, w i) + P.card) := by
  let L := play x (initial t)
  have h : (∑ i ∈ L.asked, w i) + L.seen.card ≤ worst w t := by
    simpa only [card_empty,Nat.zero_add] using bill t (fun _ _ => false) ∅ x w
  have ab := account w pos P L.asked sub
  have le : L.seen.card+L.asked.card ≤ (worst w t - ∑ i ∈ P, w i) + P.card := by omega
  calc
    _ ≤ L.seen.card + D * L.asked.card := selected t R ok A D occ x off
    _ ≤ D*(L.seen.card + L.asked.card) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right L.seen.card d) _
    _ ≤ _ := Nat.mul_le_mul_left D le

end CubeTree.PairLift
