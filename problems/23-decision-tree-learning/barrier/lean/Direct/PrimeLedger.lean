import Direct.PrimeCharge

/-! Split the weighted sums into the two basic literal events,
the two exterior specializations and the ordered-pair event. -/

open Finset UniformBarrier Direct.Oracle
open scoped Classical
noncomputable section
namespace Direct.Primes

set_option maxHeartbeats 1600000
variable {I J : Type} [DecidableEq I] {D B T : Finset I} {o : Input I} {f : Fn I}
    {P : J → Finset I} {x : J → Input I} {A : Finset J} {q : ℝ}
    {i j : I} {b : Prices f B o}

def pay (q : ℝ) (A : Finset J) (P : J → Finset I) (v : J → ℝ) :=
  ∑ t ∈ A, weightP q (P t) * v t

omit [DecidableEq I] in
theorem pay_add (q : ℝ) (A : Finset J) (P : J → Finset I) (v w : J → ℝ) :
    pay q A P (fun t => v t+w t) = pay q A P v + pay q A P w := by
  simp only [pay,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem pay_if (q : ℝ) (A : Finset J) (P : J → Finset I) (test : J → Prop) (c : ℝ) :
    pay q A P (fun t => if test t then c else 0) = total q (portion A test) P * c := by
  simp only [pay,total,portion,sum_filter,sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]

namespace Prices

variable (b : Prices f B o) (P : J → Finset I) (x : J → Input I)

def zeroLit (o : Input I) (i : I) (t : J) := i ∈ P t ∧ x t i = o i
def oneLit (o : Input I) (i : I) (t : J) := i ∈ P t ∧ x t i ≠ o i
def zeroMore (i : I) (t : J) := zeroLit P x o i t ∧
  (rank f B o i = B.card ∨ b.extra (P t) (x t) i false)
def oneMore (i : I) (t : J) := oneLit P x o i t ∧
  (rank f B o i = 1 ∧ b.extra (P t) (x t) i true)
def both (i j : I) (t : J) := b.w j < b.w i ∧ rank f B o j ≤ rank f B o i+1 ∧
  adds (f := f) (B := B) (o := o) (P t) (x t) i j

def line (q : ℝ) (A : Finset J) (i : I) :=
  pay q A P (fun t => b.literal (P t) (x t) i)

def edgeCost (q : ℝ) (A : Finset J) (i j : I) :=
  pay q A P (fun t => b.supplement (P t) (x t) i j)

theorem line_sum (q : ℝ) (A : Finset J) (i : I) :
    b.line P x q A i =
      total q (portion A (zeroLit P x o i)) P * (1-b.w i) +
      total q (portion A (oneLit P x o i)) P * b.w i +
      (total q (portion A (b.zeroMore P x i)) P +
       total q (portion A (b.oneMore P x i)) P)*b.w i := by
  rw [add_mul,← pay_if,← pay_if,← pay_if,← pay_if,← pay_add,← pay_add,← pay_add]
  unfold line
  apply congrArg (pay q A P)
  funext t
  by_cases ip : i ∈ P t
  · by_cases e : x t i = o i
    · simp [literal,zeroLit,oneLit,zeroMore,oneMore,ip,e]
    simp [literal,zeroLit,oneLit,zeroMore,oneMore,ip,e]
  simp [literal,zeroLit,oneLit,zeroMore,oneMore,ip]

theorem edge_sum (q : ℝ) (A : Finset J) (i j : I) :
    b.edgeCost P x q A i j = total q (portion A (b.both P x i j)) P * (b.w i-b.w j) := by
  rw [← pay_if]
  unfold edgeCost
  apply congrArg (pay q A P)
  funext t
  unfold supplement both
  split_ifs <;> rfl

theorem reverse_free (q : ℝ) (A : Finset J) (h : b.w i ≤ b.w j) :
    b.edgeCost P x q A i j = 0 := by
  unfold edgeCost pay
  exact sum_eq_zero (fun t _ => by simp [supplement,not_lt.mpr h])

end Prices

structure Ledger (q : ℝ) (D : Finset I) (b : Prices f B o)
    (A : Finset J) (P : J → Finset I) (x : J → Input I) : Prop where
  earlier : Earlier I D.card
  data : Uses D f
  room : (B.card:ℝ)+2 ≤ q
  valid : Valid A P x f

namespace Ledger

variable (h : Ledger q D b A P x)

include h

theorem basic (i : I) :
    total q (portion A (Prices.zeroLit P x o i)) P * (1-b.w i) +
      total q (portion A (Prices.oneLit P x o i)) P * b.w i ≤ 1/q := by
  have ok : Fits B.card q := Or.inl h.room
  have a := single_cost h.earlier h.data b.top.low ok
    (h.valid.sub (portion_sub A (Prices.zeroLit P x o i)))
    (i := i) (b := o i) (fun _ e => (in_portion.mp e).2)
  have z := single_cost h.earlier h.data b.top.low ok
    (h.valid.sub (portion_sub A (Prices.oneLit P x o i)))
    (i := i) (b := !(o i)) (fun t e => by
      obtain ⟨_,a,n⟩ := in_portion.mp e
      exact ⟨a,(show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ n⟩)
  have upper := mul_le_mul_of_nonneg_right a
    (show 0 ≤ 1-b.w i by linarith only [b.half i])
  linarith only [upper,mul_le_mul_of_nonneg_right z (b.pos i)]

theorem primary_zero (i : I) :
    total q (portion A (b.zeroMore P x i)) P ≤ 1/q :=
  single_cost h.earlier h.data b.top.low (Or.inl h.room)
    (h.valid.sub (portion_sub _ _)) (i := i) (b := o i)
    (fun _ e => (in_portion.mp e).2.1)

omit h in
theorem primary_one (ne : rank f B o i ≠ 1) :
    total q (portion A (b.oneMore P x i)) P = 0 := by
  have empty : portion A (b.oneMore P x i) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro t e
    exact ne (in_portion.mp e).2.2.1
  simp [empty,total]

end Ledger
end Direct.Primes
