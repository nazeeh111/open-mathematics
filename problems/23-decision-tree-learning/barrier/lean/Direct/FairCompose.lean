import Direct.FairReveal

/-! A direct proof by rational interpolation of the bias inequality for
a composition on disjoint blocks. It does not require that the blocks
be read one at a time. -/

open Finset UniformBarrier
noncomputable section
namespace Direct.UniformCost
set_option maxHeartbeats 1200000

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I]
variable {f : Input I → Bool} {g : Input J → Bool} {L K : ℚ}

def block {α : Type} (r : I × J → α) (i : I) : J → α := fun j => r (i,j)

def compose (f : Input I → Bool) (g : Input J → Bool) (x : Input (I × J)) : Bool :=
  f (fun i => g (block x i))

omit [Fintype I] in
theorem block_changed (r : Box (I × J)) (i : I) (j : J) (b : Bool) :
    block (set r (i,j) b) i = set (block r i) j b := by
  ext k
  simp [block,set,Function.update_apply]

omit [Fintype I] in
theorem block_same (r : Box (I × J)) (i : I) (j : J) (b : Bool) (k : I)
    (ne : k ≠ i) : block (set r (i,j) b) k = block r k := by
  ext l
  simp [block,set,Function.update_apply,ne]

namespace Bound
variable (F : Bound f L) (G : Bound g K)

def means (r : Box (I × J)) : I → ℚ := fun i => G.bias (block r i)
def credit (s : Box J) : ℚ := G.pay s - K * |G.bias s|
def budget (r : Box (I × J)) : ℚ :=
  K * extend F.pay (G.means r) + ∑ i, G.credit (block r i)

omit [Fintype I] in
theorem means_other (r : Box (I × J)) (i : I) (j : J) (b : Bool) :
    ∀ k, k ≠ i → G.means (set r (i,j) b) k = G.means r k := by
  intro k ne
  rw [means,block_same r i j b k ne]
  rfl

omit [Fintype I] in
theorem means_query (r : Box (I × J)) (i : I) (j : J) (h : r (i,j) = none) :
    G.means (set r (i,j) false) i + G.means (set r (i,j) true) i = 2 * G.means r i := by
  unfold means
  rw [block_changed,block_changed]
  exact G.mart _ _ h

theorem credits (r : Box (I × J)) (i : I) (j : J) (b : Bool) :
    (∑ k, G.credit (block (set r (i,j) b) k)) =
    G.credit (set (block r i) j b) +
      ∑ k ∈ univ.erase i, G.credit (block r k) := by
  rw [← add_sum_erase _ _ (mem_univ i),block_changed]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [block_same r i j b k (mem_erase.mp hk).1]

theorem budget_step (r : Box (I × J)) (i : I) (j : J) (h : r (i,j) = none) :
    budget F G (set r (i,j) false) + budget F G (set r (i,j) true) ≤
      2 * budget F G r + 2 := by
  have c := extend_price F.pay F.price (x := G.means r) (fun k => G.bounded (block r k))
    (G.means_other r i j false) (G.means_other r i j true) (G.means_query r i j h)
  have k := mul_le_mul_of_nonneg_left c G.nonneg
  have price := G.price (block r i) j h
  unfold budget
  rw [G.credits, G.credits,← add_sum_erase _ (fun k => G.credit (block r k)) (mem_univ i)]
  simp only [means,credit,block_changed] at k ⊢
  linarith! only [k,price]

/-- The outer payment uses the reveal distribution at the block
means. The remaining credit in each inner block pays for future
increases in the probability that its output has to be read. -/
def comp (F : Bound f L) (G : Bound g K) : Bound (compose f g) (K * L) where
  bias r := extend F.bias (G.means r)
  pay := budget F G
  nonneg := mul_nonneg G.nonneg F.nonneg
  bounded r := extend_bounded _ (fun i => G.bounded (block r i)) F.bounded
  start := by
    have e : G.means (blank : Box (I × J)) = fun _ => 0 := funext fun _ => G.start
    rw [e,extend_zero,F.start]
  initial := by
    have e : G.means (blank : Box (I × J)) = fun _ => 0 := funext fun _ => G.start
    have a (i : I) : G.credit (block (blank : Box (I × J)) i) = 0 := by
      change G.pay blank - K * |G.bias blank| = 0
      simp [G.initial,G.start]
    unfold budget
    simp only [e,extend_zero,F.initial,a,sum_const_zero,mul_zero,zero_add]
  atEnd x := by
    have e : G.means (full x) = fun i => sign (g (block x i)) :=
      funext fun i => G.atEnd (block x i)
    rw [e,extend_sign _ (fun i => g (block x i)),F.atEnd]
    rfl
  cover r := by
    have p := extend_cover F.nonneg (x := G.means r)
      (fun i => G.bounded (block r i)) F.cover
    rw [mul_assoc]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left p G.nonneg)
      (sum_nonneg fun k _ => sub_nonneg.mpr (G.cover (block r k)))
  mart := by
    rintro r ⟨i,j⟩ h
    exact extend_mart F.bias F.mart (G.means_other r i j false)
      (G.means_other r i j true) (G.means_query r i j h)
  price := by
    rintro r ⟨i,j⟩ h
    exact budget_step F G r i j h

end Bound
end Direct.UniformCost
