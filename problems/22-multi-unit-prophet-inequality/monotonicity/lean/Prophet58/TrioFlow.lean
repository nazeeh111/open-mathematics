import Prophet58.TrioArea
import Prophet58.BandFlow

/-! Flow balance in each of the three rows, including multiplicities
at the common forced boundary. -/
namespace Prophet58.Trio
noncomputable section
set_option maxRecDepth 2600
open Threshold
open Band (Tile base toll charge_le line real real_nonneg real_le_one real_zero)

variable {m p d n a b c x y z : ℕ} {xs ys zs : List Tile} {v w u : Tile}

def Flow (m p d n a b c x y z : ℕ) (xs ys zs : List Tile) :=
  d ≤ base ∧ rows m p d n a b c x y z xs ys zs = true

theorem Flow.induct {m p d : ℕ}
    {motive : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → List Tile → Prop}
    (nil : ∀ {a b c : ℕ}, p ≤ base → d ≤ base →
      |amount m (massAt m p) - (amount m a+2*amount m b+3*amount m c)| ≤ toll →
      motive 0 a b c d (2*d) (3*d) [] [] [])
    (cons : ∀ {n a b c : ℕ} {v w u : Tile} {xs ys zs : List Tile},
      Regular m v → Regular m w → Regular m u → v.take=0 → w.take=v.top → u.take=w.top →
      |W m v-(amount m a+X m w)| ≤ toll → |W m w-(amount m b+X m u)| ≤ toll →
      |W m u-amount m c| ≤ toll →
      motive n (reject m v) (reject m w) (reject m u) v.skip w.skip u.skip xs ys zs →
      motive (n+1) a b c v.top w.top u.top (v::xs) (w::ys) (u::zs))
    {n a b c x y z : ℕ} {xs ys zs : List Tile} (h : Flow m p d n a b c x y z xs ys zs) :
    motive n a b c x y z xs ys zs := by
  obtain ⟨hd,h⟩ := h
  induction n generalizing a b c x y z xs ys zs with
  | zero =>
    cases xs <;> cases ys <;> cases zs <;>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h <;> try contradiction
    obtain ⟨⟨rfl,rfl,rfl,hp⟩,h⟩ := h
    have r := difference h
    rw [amount_add,amount_add,amount_twice,amount_thrice] at r
    exact nil hp hd r
  | succ n ih =>
    cases xs <;> cases ys <;> cases zs <;>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h <;> try contradiction
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl,rfl,e,f,g⟩,v⟩,w⟩,u⟩,l⟩,t⟩,r⟩,h⟩ := h
    have l' := difference l
    have t' := difference t
    rw [amount_add] at l' t'
    exact cons (valid v) (valid w) (valid u) e f g l' t' (difference r) (ih h)

def credit (m a b c : ℕ) (s t q : ℝ) :=
  amount m a*s+amount m b*t+amount m c*q

def allowance (n : ℕ) := (3*(n:ℝ)+1)*toll

theorem toll_zero : allowance 0 = toll := by simp [allowance]

theorem toll_next (k : ℕ) : allowance (k+1) = allowance k + 3*toll := by
  unfold allowance
  rw [Nat.cast_succ]
  ring

theorem charges {s t q : ℝ} (hs : s ∈ unit) (ht : t ∈ unit) (hq : q ∈ unit)
    (l : |W m v-(amount m a+X m w)| ≤ toll)
    (r : |W m w-(amount m b+X m u)| ≤ toll)
    (o : |W m u-amount m c| ≤ toll) :
    |W m v*s-X m w*s+W m w*t-X m u*t+W m u*q-credit m a b c s t q| ≤ 3*toll := by
  have i := abs_le.mp (charge_le l hs.1 hs.2)
  have j := abs_le.mp (charge_le r ht.1 ht.2)
  have k := abs_le.mp (charge_le o hq.1 hq.2)
  unfold credit
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2,k.1,k.2]

theorem tile_credit (hv : Regular m v) (hw : Regular m w) (hu : Regular m u)
    (ev : v.take=0) (ew : w.take=v.top) (eu : u.take=w.top)
    (l : |W m v-(amount m a+X m w)| ≤ toll)
    (r : |W m w-(amount m b+X m u)| ≤ toll)
    (o : |W m u-amount m c| ≤ toll) :
    credit m a b c (real v.top) (real w.top) (real u.top) ≤
      partialArea m v (line v) + partialArea m w (line w) + partialArea m u (line u) +
      credit m (reject m v) (reject m w) (reject m u) (real v.skip) (real w.skip) (real u.skip) +
      5/4*(real v.cut+real w.cut+real u.cut) + 3*toll := by
  have h := (abs_le.mp (charges
    (s := real v.top) (t := real w.top) (q := real u.top)
    ⟨real_nonneg _,real_le_one hv.bound⟩ ⟨real_nonneg _,real_le_one hw.bound⟩
    ⟨real_nonneg _,real_le_one hu.bound⟩ l r o)).1
  rw [line_area hv,line_area hw,line_area hu,ev,ew,eu,real_zero]
  unfold credit Y at *
  linarith only [h,mul_le_mul_of_nonneg_right hv.size (real_nonneg v.cut),
    mul_le_mul_of_nonneg_right hw.size (real_nonneg w.cut),
    mul_le_mul_of_nonneg_right hu.size (real_nonneg u.cut)]

theorem split_sum (f : ℝ → ℝ) (m p d : ℕ) (xs ys zs : List Tile) (v w u : Tile) :
    sum m p d f (v::xs) (w::ys) (u::zs) =
      partialArea m v f + partialArea m w f + partialArea m u f + sum m p d f xs ys zs := by
  simp only [sum,paid]
  ring

end
end Prophet58.Trio
