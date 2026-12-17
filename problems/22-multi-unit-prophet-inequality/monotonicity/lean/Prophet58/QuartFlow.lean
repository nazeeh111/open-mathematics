import Prophet58.QuartArea
import Prophet58.BandFlow

/-! Flow balance in each of the four rows, including multiplicities
at the common forced boundary. -/
namespace Prophet58.Quart
noncomputable section
set_option maxRecDepth 2600
open Threshold
open Band (Tile base toll charge_le line real real_nonneg real_le_one real_zero)

variable {m p d n a b c f₄ x y z r₄ : ℕ} {xs ys zs us : List Tile} {v w u o₄ : Tile}

def Flow (m p d n a b c f₄ x y z r₄ : ℕ) (xs ys zs us : List Tile) :=
  d ≤ base ∧ rows m p d n a b c f₄ x y z r₄ xs ys zs us = true

theorem Flow.induct {m p d : ℕ}
    {motive : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → List Tile → List Tile → Prop}
    (nil : ∀ {a b c f₄ : ℕ}, p ≤ base → d ≤ base →
      |amount m (massAt m p) - (amount m a+2*amount m b+3*amount m c+4*amount m f₄)| ≤ toll →
      motive 0 a b c f₄ d (2*d) (3*d) (4*d) [] [] [] [])
    (cons : ∀ {n a b c f₄ : ℕ} {v w u o₄ : Tile} {xs ys zs us : List Tile},
      Regular m v → Regular m w → Regular m u → Regular m o₄ → v.take=0 → w.take=v.top → u.take=w.top → o₄.take=u.top →
      |W m v-(amount m a+X m w)| ≤ toll → |W m w-(amount m b+X m u)| ≤ toll →
      |W m u-(amount m c+X m o₄)| ≤ toll → |W m o₄-amount m f₄| ≤ toll →
      motive n (reject m v) (reject m w) (reject m u) (reject m o₄) v.skip w.skip u.skip o₄.skip xs ys zs us →
      motive (n+1) a b c f₄ v.top w.top u.top o₄.top (v::xs) (w::ys) (u::zs) (o₄::us))
    {n a b c f₄ x y z r₄ : ℕ} {xs ys zs us : List Tile} (h : Flow m p d n a b c f₄ x y z r₄ xs ys zs us) :
    motive n a b c f₄ x y z r₄ xs ys zs us := by
  obtain ⟨hd,h⟩ := h
  induction n generalizing a b c f₄ x y z r₄ xs ys zs us with
  | zero =>
    cases xs <;> cases ys <;> cases zs <;> cases us <;>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h <;> try contradiction
    obtain ⟨⟨rfl,rfl,rfl,rfl,hp⟩,h⟩ := h
    have r := difference h
    rw [amount_add,amount_add,amount_add,amount_twice,amount_thrice,amount_four] at r
    exact nil hp hd r
  | succ n ih =>
    cases xs <;> cases ys <;> cases zs <;> cases us <;>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at h <;> try contradiction
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl,rfl,rfl,e,f,g,q⟩,v⟩,w⟩,u⟩,o⟩,l⟩,t⟩,r⟩,s⟩,h⟩ := h
    have l' := difference l
    have t' := difference t
    have r' := difference r
    rw [amount_add] at l' t' r'
    exact cons (valid v) (valid w) (valid u) (valid o) e f g q l' t' r' (difference s) (ih h)

def credit (m a b c f₄ : ℕ) (s t q r₄ : ℝ) :=
  amount m a*s+amount m b*t+amount m c*q+amount m f₄*r₄

def allowance (n : ℕ) := (4*(n:ℝ)+1)*toll

theorem toll_zero : allowance 0 = toll := by simp [allowance]

theorem toll_next (k : ℕ) : allowance (k+1) = allowance k + 4*toll := by
  unfold allowance
  rw [Nat.cast_succ]
  ring

theorem charges {s t q r₄ : ℝ} (hs : s ∈ unit) (ht : t ∈ unit) (hq : q ∈ unit)
    (h₄ : r₄ ∈ unit)
    (l : |W m v-(amount m a+X m w)| ≤ toll)
    (r : |W m w-(amount m b+X m u)| ≤ toll)
    (o : |W m u-(amount m c+X m o₄)| ≤ toll)
    (o' : |W m o₄-amount m f₄| ≤ toll) :
    |W m v*s-X m w*s+W m w*t-X m u*t+W m u*q-X m o₄*q+W m o₄*r₄-
      credit m a b c f₄ s t q r₄| ≤ 4*toll := by
  have i := abs_le.mp (charge_le l hs.1 hs.2)
  have j := abs_le.mp (charge_le r ht.1 ht.2)
  have k := abs_le.mp (charge_le o hq.1 hq.2)
  have k₄ := abs_le.mp (charge_le o' h₄.1 h₄.2)
  unfold credit
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2,k.1,k.2,k₄.1,k₄.2]

theorem tile_credit (hv : Regular m v) (hw : Regular m w) (hu : Regular m u) (h₄ : Regular m o₄)
    (ev : v.take=0) (ew : w.take=v.top) (eu : u.take=w.top) (e₄ : o₄.take=u.top)
    (l : |W m v-(amount m a+X m w)| ≤ toll)
    (r : |W m w-(amount m b+X m u)| ≤ toll)
    (o : |W m u-(amount m c+X m o₄)| ≤ toll)
    (o' : |W m o₄-amount m f₄| ≤ toll) :
    credit m a b c f₄ (real v.top) (real w.top) (real u.top) (real o₄.top) ≤
      partialArea m v (line v) + partialArea m w (line w) + partialArea m u (line u) +
      partialArea m o₄ (line o₄) +
      credit m (reject m v) (reject m w) (reject m u) (reject m o₄) (real v.skip) (real w.skip) (real u.skip) (real o₄.skip) +
      5/4*(real v.cut+real w.cut+real u.cut+real o₄.cut) + 4*toll := by
  have h := (abs_le.mp (charges
    (s := real v.top) (t := real w.top) (q := real u.top) (r₄ := real o₄.top)
    ⟨real_nonneg _,real_le_one hv.bound⟩ ⟨real_nonneg _,real_le_one hw.bound⟩
    ⟨real_nonneg _,real_le_one hu.bound⟩ ⟨real_nonneg _,real_le_one h₄.bound⟩ l r o o')).1
  rw [line_area hv,line_area hw,line_area hu,line_area h₄,ev,ew,eu,e₄,real_zero]
  unfold credit Y at *
  linarith only [h,mul_le_mul_of_nonneg_right hv.size (real_nonneg v.cut),
    mul_le_mul_of_nonneg_right hw.size (real_nonneg w.cut),
    mul_le_mul_of_nonneg_right hu.size (real_nonneg u.cut),
    mul_le_mul_of_nonneg_right h₄.size (real_nonneg o₄.cut)]

theorem split_sum (f : ℝ → ℝ) (m p d : ℕ) (xs ys zs us : List Tile) (v w u o₄ : Tile) :
    sum m p d f (v::xs) (w::ys) (u::zs) (o₄::us) =
      partialArea m v f + partialArea m w f + partialArea m u f + partialArea m o₄ f +
      sum m p d f xs ys zs us := by
  simp only [sum,paid]
  ring

end
end Prophet58.Quart
