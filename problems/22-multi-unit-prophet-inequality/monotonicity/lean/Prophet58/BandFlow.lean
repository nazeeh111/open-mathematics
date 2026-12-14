import Prophet58.BandArea
import Prophet58.Sharp

/-! Interpret the two streams of intervals as approximate balance
equations. At the forced boundary the second stream has twice the
weight, because two slots remain there. -/
namespace Prophet58.Band
noncomputable section
set_option maxRecDepth 1800
open Threshold

variable {m p d n a b x y : ℕ} {xs ys : List Tile} {v w : Tile}

def Flow (m p d n a b x y : ℕ) (xs ys : List Tile) :=
  d ≤ base ∧ rows m p d n a b x y xs ys = true

theorem Flow.induct {m p d : ℕ}
    {motive : ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → Prop}
    (nil : ∀ {a b : ℕ}, p ≤ base → d ≤ base →
      |amount m (massAt m p) - (amount m a+2*amount m b)| ≤ toll →
      motive 0 a b d (2*d) [] [])
    (cons : ∀ {n a b : ℕ} {v w : Tile} {xs ys : List Tile},
      Regular m v → Regular m w → v.take=0 → w.take=v.top →
      |W m v - (amount m a+X m w)| ≤ toll → |W m w-amount m b| ≤ toll →
      motive n (reject m v) (reject m w) v.skip w.skip xs ys →
      motive (n+1) a b v.top w.top (v::xs) (w::ys))
    {n a b x y : ℕ} {xs ys : List Tile} (h : Flow m p d n a b x y xs ys) :
    motive n a b x y xs ys := by
  obtain ⟨hd,h⟩ := h
  induction n generalizing a b x y xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h
      <;> try contradiction
    obtain ⟨⟨rfl,rfl,hp⟩,h⟩ := h
    have u := difference h
    rw [amount_add,amount_twice] at u
    exact nil hp hd u
  | succ n ih =>
    cases xs <;> cases ys <;> simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h
      <;> try contradiction
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl,e,g⟩,v⟩,w⟩,l⟩,r⟩,h⟩ := h
    have u := difference l
    rw [amount_add] at u
    exact cons (valid v) (valid w) e g u (difference r) (ih h)

def credit (m a b : ℕ) (s t : ℝ) := amount m a*s+amount m b*t

def allowance (n : ℕ) := (2*(n:ℝ)+1)*toll

theorem charge_le {r c z : ℝ} (h : |r-c| ≤ toll) (hz : 0 ≤ z) (hu : z ≤ 1) :
    |r*z-c*z| ≤ toll := by
  rw [← sub_mul,abs_mul,abs_of_nonneg hz]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans h

theorem toll_zero : allowance 0 = toll := by simp [allowance]

theorem toll_next (k : ℕ) : allowance (k+1) = allowance k + 2*toll := by
  unfold allowance
  rw [Nat.cast_succ]
  ring

theorem pair_charge {s t : ℝ} (hs : s ∈ unit) (ht : t ∈ unit)
    (l : |W m v - (amount m a+X m w)| ≤ toll)
    (r : |W m w-amount m b| ≤ toll) :
    |W m v*s-X m w*s+W m w*t-credit m a b s t| ≤ 2*toll := by
  have p := abs_le.mp (charge_le l hs.1 hs.2)
  have q := abs_le.mp (charge_le r ht.1 ht.2)
  unfold credit
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

theorem tile_credit (hv : Regular m v) (hw : Regular m w)
    (ev : v.take=0) (ew : w.take=v.top)
    (l : |W m v - (amount m a+X m w)| ≤ toll)
    (r : |W m w-amount m b| ≤ toll) :
    credit m a b (real v.top) (real w.top) ≤
      partialArea m v (line v) + partialArea m w (line w) +
      credit m (reject m v) (reject m w) (real v.skip) (real w.skip) +
      5/4*(real v.cut+real w.cut) + 2*toll := by
  have u := (abs_le.mp (pair_charge
    (s := real v.top) (t := real w.top)
    ⟨real_nonneg _,real_le_one hv.bound⟩ ⟨real_nonneg _,real_le_one hw.bound⟩ l r)).1
  rw [line_area hv,line_area hw,ev,ew,real_zero]
  unfold credit Y at *
  linarith only [u,mul_le_mul_of_nonneg_right hv.size (real_nonneg v.cut),
    mul_le_mul_of_nonneg_right hw.size (real_nonneg w.cut)]

theorem split_sum (f : ℝ → ℝ) (m p d : ℕ) (xs ys : List Tile) (v w : Tile) :
    sum m p d f (v::xs) (w::ys) =
      partialArea m v f + partialArea m w f + sum m p d f xs ys := by
  simp only [sum,paid]
  ring

end
end Prophet58.Band
