import Direct.RuleLines
import Direct.PrimeCover
import Direct.PrimeLedger

/-! Pay for at most one direction of each unordered pair, omitting the
diagonal. Combine these rules and the individual charges. Import the
weighted ledger first so that both arguments share the generated
unfolding theorem for the supplement. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes.Flow

set_option maxHeartbeats 1800000

variable {I : Type} [DecidableEq I] {D B : Finset I} {f : Fn I} {o : Input I}
  {h : ℕ} {q A C : ℝ} {u : ℕ → ℝ} {b : Prices f B o} {i j : I}

def charge (q C : ℝ) (b : Prices f B o) (i j : I) :=
  if b.w j < b.w i then C*(1/q)^2 else 0

namespace Budget
variable (z : Budget D h q A C u b)
include z

theorem edge (ib : i ∈ B) (jb : j ∈ B) :
    Supply D 1 (h+2) q (charge q C b i j) (fun P x => b.supplement P x i j) := by
  unfold charge
  by_cases pay : b.w j < b.w i
  case neg =>
    rw [if_neg pay]
    exact Supply.zero le_rfl fun _ _ => by simp [Prices.supplement,pay]
  rw [if_pos pay]
  by_cases near : rank f B o j ≤ rank f B o i+1
  case neg =>
    exact Supply.zero (mul_nonneg z.rates.cp (sq_nonneg _))
      fun _ _ => by simp [Prices.supplement,near]
  have ne : i ≠ j := by rintro rfl; exact (lt_irrefl _ pay)
  have m := b.fair.edge i j near
  have l := (Price.falling (rank_le f B o j)).trans (b.fair.lower j)
  have n : b.w i - b.w j ≤ 1/2-Price.p B.card := sub_le_sub (b.half i) l
  have inside : ({i,j} : Finset I) ⊆ B := insert_subset ib (singleton_subset_iff.mpr jb)
  have size : ({i,j} : Finset I).card = 2 := by simp [ne]
  by_cases full : loss f B o i j = B.card
  · rw [full] at m
    have ok : ok D 1 (h+2) {i,j} := ⟨inside.trans (b.top.sub z.data),by omega,by omega⟩
    have e := Supply.scale (Serve.atom (q := q) ok (turn j o)) (sub_nonneg.mpr pay.le)
    rw [weightP,size] at e
    apply e.relax (mul_le_mul_of_nonneg_right (z.rates.last _ m n) (sq_nonneg _))
    intro P x
    simp only [Prices.supplement,Prices.adds,mark,agree_two ne,pay,near,full,true_and,
      true_or,and_true]
    split <;> simp
  have sm := lt_of_le_of_ne (loss_le f B o i j) full
  obtain ⟨_,_,_,_,live,low⟩ := second_spec b.top ib jb sm
  obtain ⟨y,hit⟩ := live
  have nz : ∃ y, second f B o i j y ≠ false := ⟨y,by unfold second; rw [hit]; decide⟩
  have ext := Side.inside z.side z.rates.pos (b.top.sub z.data)
    (z.data.coefficient B (turn j o) (pair f B o i j).set) low nz sm inside size.le (turn j o)
  rw [weightP,size] at ext
  apply (Supply.scale ext (sub_nonneg.mpr pay.le)).relax
  · linarith only [mul_le_mul_of_nonneg_right (z.rates.pair _ sm _ m n) (sq_nonneg (1/q))]
  intro P x
  simp only [Prices.supplement,Prices.adds,mark,agree_two ne,pay,near,full,true_and,false_or,
    and_assoc,second]
  split <;> simp

end Budget

theorem offdiag (B : Finset I) (i : I) (hi : i ∈ B) (x : ℝ) :
    (∑ j ∈ B, if i = j then 0 else x) = ((B.card:ℝ)-1)*x := by
  have e : ∀ j ∈ B.erase i, (if i = j then (0:ℝ) else x) = x :=
    fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1)
  rw [← add_sum_erase B _ hi,if_pos rfl,zero_add,sum_congr rfl e,sum_const,
    nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]

theorem charge_sum (b : Prices f B o) (q : ℝ) (pos : 0 ≤ C) :
    (∑ i ∈ B, ∑ j ∈ B, charge q C b i j) ≤ (B.card:ℝ)*((B.card:ℝ)-1)/2*C*(1/q)^2 := by
  let fee := C*(1/q)^2
  have h : 0 ≤ fee := mul_nonneg pos (sq_nonneg _)
  have step : ∀ i ∈ B, ∑ j ∈ B, (charge q C b i j + charge q C b j i) ≤
      ((B.card:ℝ)-1)*fee := by
    intro i hi
    rw [← offdiag B i hi fee]
    apply sum_le_sum
    intro j _
    by_cases eq : i = j
    · simp [eq,charge]
    rw [if_neg eq]
    by_cases first : b.w j < b.w i
    · simp [charge,first,not_lt_of_ge first.le,fee]
    simp only [charge,if_neg first,zero_add]
    split
    · exact le_rfl
    exact h
  have t := sum_le_sum step
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  have eq : (∑ i ∈ B, ∑ j ∈ B, charge q C b j i) = ∑ i ∈ B, ∑ j ∈ B, charge q C b i j :=
    sum_comm
  rw [eq] at t
  dsimp only [fee] at t
  linarith only [t]

theorem Budget.finish (z : Budget D h q A C u b) :
    Serve D 1 (h+2) q 1 (Mono f) := by
  have a := Supply.sum (A := B) (V := fun i P x => b.literal P x i)
    (c := fun _ => (1+A)*(1/q)) (fun i hi => z.line hi)
  have e := Supply.sum (A := B) (V := fun i P x => ∑ j ∈ B, b.supplement P x i j)
    (c := fun i => ∑ j ∈ B, charge q C b i j)
    (fun i hi => Supply.sum (A := B) (V := fun j P x => b.supplement P x i j)
      (c := charge q C b i) (fun j hj => z.edge hi hj))
  obtain ⟨R,r,cost,got⟩ := a.add e
  refine Serve.from_rule r (cost.trans ?_) fun P x mono => (b.covered mono).trans (got P x)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (add_le_add (le_refl _) (charge_sum b q z.rates.cp))
  have one : q*(1/q) = 1 := by have := z.rates.pos;field_simp
  have bound := mul_le_mul_of_nonneg_right z.rates.bound (one_div_pos.mpr z.rates.pos).le
  rw [one] at bound
  convert bound using 1
  ring

end Direct.Primes.Flow
