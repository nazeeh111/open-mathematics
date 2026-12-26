import Prophet58.TurnFlow

/-! Two evaluations of the same partition. A signed correction appears
only at the leaf with both slots still open. -/
namespace Prophet58.Turn
noncomputable section
open Threshold Band
set_option maxRecDepth 1800
set_option maxHeartbeats 1200000

variable {m p d e z n a b x y : ℕ} {xs ys : List Tile} {v w : Tile}
    (A : Maximizer 1 m)

theorem upper_pair (hv : Regular m v) (hw : Regular m w)
    (l : |W m v - (amount m a+X m w)| ≤ tol)
    (r : |W m w-amount m b| ≤ tol) (hn : n+1 ≤ m+1) :
    partialArea m v A.f + partialArea m w A.f +
        credit m (reject m v) (reject m w) (matrix A.f 0 n) (matrix A.f 1 n) ≤
      credit m a b (matrix A.f 0 (n+1)) (matrix A.f 1 (n+1)) + 2*tol := by
  have h := (abs_le.mp (tight_pair (box A (Nat.zero_le 1) hn) (box A le_rfl hn) l r)).2
  have e := slot_pay A hv hn (Nat.zero_le 1)
  have g := slot_pay A hw hn le_rfl
  rw [prev] at e
  rw [prev] at g
  unfold credit Y at *
  linarith only [e,g,h]

theorem payment_upper (h : path m p d e z n a b x y xs ys = true) (hn : n ≤ m+1) :
    sum m p d A.f xs ys ≤
      credit m a b (matrix A.f 0 n) (matrix A.f 1 n) + error n := by
  refine path_induction (motive := fun n a b _ _ xs ys => n ≤ m+1 →
    sum m p d A.f xs ys ≤ credit m a b (matrix A.f 0 n) (matrix A.f 1 n) + error n)
    ?_ ?_ h hn
  · intro a b hp t _ hn
    have u := box A (Nat.zero_le 1) hn
    simp [first_row] at u
    have s := (abs_le.mp (tight_mul t u.1 u.2)).2
    simp only [sum,Band.paid,credit,first_row,tol_zero,Nat.cast_zero,Nat.cast_one]
    linarith only [s,terminal_pay A (d := d) hp]
  · intro n a b v w xs ys hv hw ev ew _ _ h1 h2 ih hn
    have z := upper_pair A hv hw h1 h2 hn
    rw [split_sum,tol_next]
    linarith only [z,ih (by omega)]

def bias (d e : ℕ) := real e-2*real d

theorem lower_pair (hv : Regular m v) (hw : Regular m w)
    (ev : v.take=0) (ew : w.take=v.top) (cv : v.cut=0) (cw : w.cut=0)
    (l : |W m v - (amount m a+X m w)| ≤ tol)
    (r : |W m w-amount m b| ≤ tol) :
    credit m a b (real v.top) (real w.top) ≤
      partialArea m v (line v) + partialArea m w (line w) +
      credit m (reject m v) (reject m w) (real v.skip) (real w.skip) + 2*tol := by
  have u := (abs_le.mp (tight_pair
    (s := real v.top) (t := real w.top)
    ⟨real_nonneg _,real_le_one hv.bound⟩ ⟨real_nonneg _,real_le_one hw.bound⟩ l r)).1
  rw [line_area hv,line_area hw,ev,ew,cv,cw,real_zero]
  unfold credit Y at *
  linarith only [u]

theorem payment_lower {f : ℝ → ℝ} (hf : Continuous f)
    (h : path m p d e z n a b x y xs ys = true) (hd : d ≤ base)
    (he : |bias d e| ≤ 1) (hs : coversLine f (ending p d))
    (ax : ∀ v ∈ xs, coversLine f v) (ay : ∀ w ∈ ys, coversLine f w) :
    credit m a b (real x) (real y) ≤
      sum m p d f xs ys + error n + tol + real z * bias d e := by
  refine path_induction (motive := fun n a b x y xs ys =>
    (∀ v ∈ xs, coversLine f v) → (∀ w ∈ ys, coversLine f w) →
    credit m a b (real x) (real y) ≤
      sum m p d f xs ys + error n + tol + real z * bias d e) ?_ ?_ h ax ay
  · intro a b hp t g _ _
    have s := slot_le m (t := ending p d) hp le_rfl (line_cont _) hf hs
    rw [line_end,end_constant m hp] at s
    have u := (abs_le.mp (tight_mul t (real_nonneg d) (real_le_one hd))).1
    have v : |(amount m b-real z)*bias d e| ≤ tol := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) he).trans g
    have r := (abs_le.mp v).2
    simp only [sum,Band.paid,zero_add,credit,tol_zero]
    unfold bias at r ⊢
    linarith only [s,u,r]
  · intro n a b v w xs ys hv hw ev ew cv cw h1 h2 ih ax ay
    have r := ih (fun t ht => ax t (List.mem_cons_of_mem _ ht))
      (fun t ht => ay t (List.mem_cons_of_mem _ ht))
    have l := slot_le m hv.lo hv.hi (line_cont _) hf (ax _ List.mem_cons_self)
    have u := slot_le m hw.lo hw.hi (line_cont _) hf (ay _ List.mem_cons_self)
    have c := lower_pair hv hw ev ew cv cw h1 h2
    rw [split_sum,tol_next]
    linarith only [r,l,u,c]

end
end Prophet58.Turn
