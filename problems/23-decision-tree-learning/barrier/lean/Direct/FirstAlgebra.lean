import Direct.FirstMajor

/-! The cap bound for first nonvanishing polynomial tests over the binary polynomial ring. -/

open Finset
open scoped Classical
noncomputable section
namespace Direct.First
set_option maxHeartbeats 1100000

namespace Algebra
variable {U : Type} [Fintype U] {n d m : ℕ} {x : U → Point n}

/-- A squarefree polynomial of degree at most d. -/
def value (d : ℕ) (c : Point n → R) (X : Point n) : R :=
  ∑ S ∈ slots n d 0, if S ⊆ X then c S else 0

theorem weighted {h : ℕ} {w : U → R} (c : Point n → R)
    (all : ∀ Q : Point n, Q.card ≤ d → mom x w h Q = 0) :
    (∑ u, w u * value d c (x u) * tag (x u)^h) = 0 := by
  simp only [value, mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro S hs
  have z := all S (by simpa [slots] using hs)
  have q := congrArg (fun t => c S * t) z
  dsimp only [mom] at q
  rw [mul_zero,mul_sum] at q
  apply Eq.trans _ q
  apply sum_congr rfl
  intro u _
  by_cases inside : S ⊆ x u <;> simp [inside,mul_left_comm,mul_comm,mul_assoc]

/-- A test only needs a low-degree witness on its own cell that
vanishes on every later cell. Its behavior on earlier cells is free. -/
structure Sweep (x : U → Point n) (d : ℕ) where
  index : U → ℕ
  c : ℕ → Point n → R
  live : ∀ u, value d (c (index u)) (x u) ≠ 0
  valid : ∀ u i, value d (c i) (x u) ≠ 0 → index u ≤ i

def cell (o : Sweep x d) (i : ℕ) : Finset U := univ.filter (fun u => o.index u = i)

theorem triangular {w : U → R} (distinct : Function.Injective x) (o : Sweep x d)
    (cap : ∀ i, (cell o i).card ≤ m)
    (all : ∀ h < m, ∀ Q : Point n, Q.card ≤ d → mom x w h Q = 0) : w = 0 := by
  suffices aux : ∀ i, ∀ u, o.index u = i → w u = 0 by
    funext u
    exact aux _ u rfl
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let v := fun u => w u * value d (o.c i) (x u)
    have z : ∀ u ∈ cell o i, v u = 0 := by
      apply powers_zero (cap i) distinct
      intro j hj
      apply Eq.trans _ (weighted (o.c i) (all j hj))
      rw [cell,sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases e : o.index u = i
      · rw [if_pos e]
      rw [if_neg e]
      by_cases val : value d (o.c i) (x u) = 0
      · rw [val,mul_zero,zero_mul]
      rw [ih _ (lt_of_le_of_ne (o.valid u i val) e) u rfl,zero_mul,zero_mul]
    intro u here
    have pass := o.live u
    rw [here] at pass
    exact (mul_eq_zero.mp (z u (mem_filter.mpr ⟨mem_univ _,here⟩))).resolve_right pass

theorem sample (distinct : Function.Injective x) (o : Sweep x d)
    (bound : m ≤ 2^n) (cap : ∀ i, (cell o i).card ≤ m) :
    Fintype.card U ≤ limit n d m := by
  have inj : Function.Injective (data x d m) := by
    intro v w eq
    apply sub_eq_zero.mp
    apply triangular distinct o cap
    apply all_moments bound
    intro a ha P hp
    exact congrFun (show data x d m (v-w) = 0 by rw [map_sub, eq, sub_self])
      ⟨⟨a,ha⟩,⟨P,hp⟩⟩
  simpa only [Module.finrank_pi,columns_count] using LinearMap.finrank_le_finrank_of_injective inj

theorem cap (distinct : Function.Injective x) (o : Sweep x d)
    (J : Finset ℕ) (bound : m ≤ 2^n) :
    ∑ i ∈ J, min (cell o i).card m ≤ limit n d m := by
  have choice : ∀ i, ∃ B ⊆ cell o i, B.card = min (cell o i).card m :=
    fun _ => exists_subset_card_eq (min_le_left _ _)
  choose B sub size using choice
  have sep : (J : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u hi hj
    exact ne ((mem_filter.mp (sub i hi)).2.symm.trans (mem_filter.mp (sub j hj)).2)
  let T := J.biUnion B
  have count : Fintype.card ↥T = ∑ i ∈ J, min (cell o i).card m := by
    unfold T
    rw [Fintype.card_coe,card_biUnion sep]
    exact sum_congr rfl fun i _ => size i
  rw [← count]
  let u : Sweep (fun y : ↥T => x y.val) d :=
    ⟨fun y => o.index y.val,o.c,fun y => o.live y.val,fun y => o.valid y.val⟩
  apply sample (fun _ _ h => Subtype.ext (distinct h)) u bound
  intro i
  apply le_trans _ ((size i).le.trans (min_le_right _ _))
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro y hy
  have here : o.index y.val = i := (mem_filter.mp hy).2
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp y.property
  have eq := (mem_filter.mp (sub j hj)).2.symm.trans here
  exact eq ▸ hj

end Algebra

end Direct.First
