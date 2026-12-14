import Prophet58.BandFlow

/-!
Each assignment gives a bound for the true optimizing separator,
irrespective of which line minimizes at a proposed breakpoint.
-/

namespace Prophet58.Band
noncomputable section
set_option maxRecDepth 1800
open Threshold Set

variable {m p d n a b x y j : ℕ} {xs ys : List Tile} {v w : Tile}
    (A : Maximizer 1 m)

theorem box (hj : j ≤ 1) (hn : n ≤ m+1) : matrix A.f j n ∈ unit := by
  have l : 0 < A.f 1 := A.nn.trans_lt A.strict
  have h := matrix_box A.cont (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩) l hj hn
  rwa [A.root] at h

theorem first_row (j : ℕ) : matrix A.f j 0 = A.f 1*((j:ℝ)+1) := by
  have e := forced_cell A.cont (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)
    (fun _ ht => A.mono ht.2) j 0
  rwa [cell,div_eq_iff (by positivity)] at e

theorem terminal_pay {p d : ℕ} (hp : p ≤ base) :
    partialArea m (ending p d) A.f ≤ A.f 1 * amount m (massAt m p) := by
  rw [← end_constant (d := d) m hp]
  apply slot_le m hp le_rfl A.cont continuous_const
  intro q hq
  apply A.mono
  exact hq.2.trans (real_le_one le_rfl)

theorem slot_pay (hv : Regular m v) (hn : n+1 ≤ m+1) (hj : j ≤ 1) :
    partialArea m v A.f ≤ W m v*matrix A.f j (n+1) -
      X m v*prev (matrix A.f) j (n+1) - Y m v*matrix A.f j n := by
  rw [← plane_area hv]
  refine slot_le m hv.lo hv.hi A.cont (plane_cont _ _ _) ?_
  intro q hq
  exact supports A.cont 1 (m+1) j hj _ hn q
    ⟨(real_nonneg v.lo).trans hq.1,hq.2.trans (real_le_one hv.hi)⟩

theorem paired (hv : Regular m v) (hw : Regular m w)
    (l : |W m v - (amount m a+X m w)| ≤ toll)
    (r : |W m w-amount m b| ≤ toll) (hn : n+1 ≤ m+1) :
    partialArea m v A.f + partialArea m w A.f +
        credit m (reject m v) (reject m w) (matrix A.f 0 n) (matrix A.f 1 n) ≤
      credit m a b (matrix A.f 0 (n+1)) (matrix A.f 1 (n+1)) + 2*toll := by
  have h := (abs_le.mp (pair_charge (box A (Nat.zero_le 1) hn) (box A le_rfl hn) l r)).2
  have e := slot_pay A hv hn (Nat.zero_le 1)
  have g := slot_pay A hw hn le_rfl
  rw [prev] at e
  rw [prev] at g
  unfold credit Y at *
  linarith only [e,g,h]

theorem payment_upper (h : Flow m p d n a b x y xs ys) (hn : n ≤ m+1) :
    sum m p d A.f xs ys ≤
      credit m a b (matrix A.f 0 n) (matrix A.f 1 n) + allowance n := by
  refine Flow.induct (motive := fun n a b _ _ xs ys => n ≤ m+1 →
    sum m p d A.f xs ys ≤ credit m a b (matrix A.f 0 n) (matrix A.f 1 n) + allowance n)
    ?_ ?_ h hn
  · intro a b hp hd t hn
    have u := box A (Nat.zero_le 1) hn
    simp [first_row] at u
    have s := (abs_le.mp (charge_le t u.1 u.2)).2
    simp only [sum,paid,credit,first_row,toll_zero,Nat.cast_zero,Nat.cast_one]
    linarith only [s,terminal_pay A (d := d) hp]
  · intro n a b v w xs ys hv hw ev ew h1 h2 ih hn
    have z := paired A hv hw h1 h2 hn
    rw [split_sum,toll_next]
    linarith only [z,ih (by omega)]

end
end Prophet58.Band
