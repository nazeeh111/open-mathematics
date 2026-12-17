import Direct.PrimeRanks
import Direct.PrimeSupport
import Direct.PrimePath

/-! A high price gives a lower-degree coefficient via the last
preceding rank on a path. This avoids any choice of a polynomial
representation in the statement of the final bound. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1400000
variable {I : Type} [DecidableEq I] {f : Fn I} {B U : Finset I}
    {i j : I} {x y o : Input I} {w : I → ℝ} {k : ℕ}

structure First (f : Fn I) (B : Finset I) (o : Input I) (w : I → ℝ)
    (i : I) (U : Finset I) (k : ℕ) : Prop where
  sub : U ⊆ B
  mem : i ∈ U
  size : U.card = rank f B o i
  live : occurs f B o U
  low : Low k (coeff f B o U)
  small : k ≤ rank f B o i
  cap : w i ≤ Price.p k
  cost : (k:ℝ) * w i ≤ 4/3

theorem first_choice (top : Highest f B)
    (fair : Price.Fair (rank f B o) (loss f B o) B.card w)
    (i : I) (small : rank f B o i < B.card) :
    ∃ U k, First f B o w i U k := by
  by_cases low : w i ≤ Price.p (rank f B o i)
  · let h := single f B o i
    obtain ⟨mem,occ⟩ := h.yes small
    refine ⟨h.set,rank f B o i,h.sub,mem,rfl,occ,top.coeff_low h.sub o,le_rfl,low,?_⟩
    exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans (Price.limit _)
  obtain ⟨j,near,high⟩ := fair.predecessor _ (lt_of_not_ge low)
  let h := single f B o j
  have under : rank f B o j < B.card := by omega
  obtain ⟨mem,hit⟩ := h.yes under
  have diff : i ∉ h.set := by
    intro inside
    have e : rank f B o i ≤ rank f B o j := single_upper h.sub inside hit
    omega
  let V := insert i h.set
  have inB : i ∈ B := (single f B o i).sub ((single f B o i).yes small).1
  have sub : V ⊆ B := insert_subset inB h.sub
  have member : i ∈ V := mem_insert_self _ _
  have count : V.card = rank f B o i := (card_insert_of_not_mem diff).trans near
  have eq : coeff f B o V = coeff f B o h.set := by
    funext y
    have zero : coeff f B (turn i o) V y = false := by
      by_contra! nonzero
      have yes : occurs f B (turn i o) V := ⟨y,by simpa using nonzero⟩
      have e := pair_upper sub (show j ∈ V from mem_insert_of_mem mem) member yes
      omega
    rw [coeff_step member sub,show V.erase i = h.set by exact erase_insert diff] at zero
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ zero
  have hi := fair.upper i
  rw [show rank f B o i-1 = rank f B o j by omega] at hi
  refine ⟨V,rank f B o j,sub,member,count,?_,?_,by omega,hi,?_⟩
  · unfold occurs
    rw [eq]
    exact hit
  · rw [eq]
    exact top.coeff_low h.sub o
  exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans (Price.limit _)

structure Prices (f : Fn I) (B : Finset I) (o : Input I) where
  top : Highest f B
  big : 3 ≤ B.card
  norm : Normalized f B o
  w : I → ℝ
  fair : Price.Fair (rank f B o) (loss f B o) B.card w
  miss : I → Finset I
  len : I → ℕ
  first : ∀ i, rank f B o i < B.card → First f B o w i (miss i) (len i)

theorem choose_prices (top : Highest f B) (big : 3 ≤ B.card) (norm : Normalized f B o) :
    Nonempty (Prices f B o) := by
  have law : Price.Laws (rank f B o) (loss f B o) :=
    ⟨fun _ _ _ => split_loss _ _ _,fun _ _ => rise _ _ _⟩
  obtain ⟨b,fair⟩ := Price.prices law B.card (rank_le _ _ _) (loss_le _ _ _)
  have each : ∀ i, ∃ U k, rank f B o i < B.card → First f B o b i U k := by
    intro i
    by_cases small : rank f B o i < B.card
    · obtain ⟨U,k,ok⟩ := first_choice top fair i small
      exact ⟨U,k,fun _ => ok⟩
    exact ⟨∅,0,fun z => (small z).elim⟩
  choose U k h using each
  exact ⟨top,big,norm,b,fair,U,k,h⟩

def second (f : Fn I) (B : Finset I) (o : Input I) (i j : I) :=
  coeff f B (turn j o) (pair f B o i j).set

theorem second_spec (h : Highest f B) (hi : i ∈ B) (hj : j ∈ B) (small : loss f B o i j < B.card) :
    let U := (pair f B o i j).set
    U ⊆ B ∧ i ∈ U ∧ j ∈ U ∧ U.card = loss f B o i j ∧
      occurs f B (turn j o) U ∧ Low (loss f B o i j) (second f B o i j) := by
  dsimp only
  have eq : loss f B o i j = (pair f B o i j).set.card := if_pos ⟨hi,hj⟩
  rw [eq] at small ⊢
  obtain ⟨a,b,c⟩ := (pair f B o i j).yes small
  exact ⟨(pair f B o i j).sub,a,b,rfl,c,h.coeff_low (pair f B o i j).sub _⟩

namespace Prices
variable (b : Prices f B o)

theorem pos (i : I) : 0 ≤ b.w i := (Price.pos _).le.trans (b.fair.lower _)
theorem half (i : I) : b.w i ≤ 1/2 := (b.fair.upper _).trans (Price.le_half _)
theorem first_bit (h : rank f B o i = 1) : b.miss i = {i} ∧ b.w i = 1/2 := by
  have t := b.first i (by have := b.big; omega)
  have eq : (b.miss i).card = 1 := t.size.trans h
  obtain ⟨j,id⟩ := card_eq_one.mp eq
  have mem := t.mem
  rw [id,mem_singleton] at mem
  have p := b.fair.lower i
  rw [h,Price.half (by decide)] at p
  exact ⟨by rw [id,mem],le_antisymm (b.half i) p⟩

end Prices
end Direct.Primes
