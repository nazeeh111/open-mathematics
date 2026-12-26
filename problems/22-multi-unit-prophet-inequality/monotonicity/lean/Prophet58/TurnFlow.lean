import Prophet58.TurnTest
import Prophet58.BandBound

/-! Interpret the approximate beta-mass balances with a separate record
of the mass entering the two-slot forced state. -/
namespace Prophet58.Turn
noncomputable section
open Threshold Band
set_option maxRecDepth 1800

variable {m p d n a b x y : ℕ} {xs ys : List Tile} {v w : Tile}

def tol : ℝ := 1/10^12

theorem close_real {m a b : ℕ} (h : close m a b = true) :
    |amount m a - amount m b| ≤ tol := by
  simp only [close,decide_eq_true_eq] at h
  have p := (Nat.cast_le (α := ℝ)).mpr h.1
  have q := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at p q
  rw [amount,amount,tol,← sub_div,abs_div,abs_of_pos (denominator m),
    div_le_div_iff₀ (denominator m) (by norm_num),← abs_of_pos (show (0:ℝ) < 10^12 by norm_num),
    ← abs_mul,abs_le]
  constructor <;> linarith only [p,q]

theorem path_induction {m p d e z : ℕ}
    {motive : ℕ → ℕ → ℕ → ℕ → ℕ → List Tile → List Tile → Prop}
    (nil : ∀ {a b : ℕ}, p ≤ base →
      |amount m (massAt m p) - (amount m a+2*amount m b)| ≤ tol →
      |amount m b-real z| ≤ tol →
      motive 0 a b d e [] [])
    (cons : ∀ {n a b : ℕ} {v w : Tile} {xs ys : List Tile},
      Regular m v → Regular m w → v.take=0 → w.take=v.top → v.cut=0 → w.cut=0 →
      |W m v - (amount m a+X m w)| ≤ tol → |W m w-amount m b| ≤ tol →
      motive n (reject m v) (reject m w) v.skip w.skip xs ys →
      motive (n+1) a b v.top w.top (v::xs) (w::ys))
    {n a b x y : ℕ} {xs ys : List Tile} (h : path m p d e z n a b x y xs ys = true) :
    motive n a b x y xs ys := by
  induction n generalizing a b x y xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
      <;> try contradiction
    obtain ⟨⟨⟨rfl,rfl,hp⟩,h⟩,t⟩ := h
    have u := close_real h
    rw [amount_add,amount_twice] at u
    have f := close_real t
    rw [amount_root] at f
    exact nil hp u f
  | succ n ih =>
    cases xs <;> cases ys <;> simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
      <;> try contradiction
    obtain ⟨⟨⟨⟨⟨⟨rfl,rfl,r₁,r₂,t₁,t₂⟩,v⟩,w⟩,l⟩,r⟩,h⟩ := h
    have u := close_real l
    rw [amount_add] at u
    exact cons (valid v) (valid w) r₁ r₂ t₁ t₂ u (close_real r) (ih h)

def error (n : ℕ) := (2*(n:ℝ)+1)*tol

theorem tight_mul {r c z : ℝ} (h : |r-c| ≤ tol) (hz : 0 ≤ z) (hu : z ≤ 1) :
    |r*z-c*z| ≤ tol := by
  rw [← sub_mul,abs_mul,abs_of_nonneg hz]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans h

theorem tol_zero : error 0 = tol := by simp [error]

theorem tol_next (k : ℕ) : error (k+1) = error k + 2*tol := by
  unfold error
  rw [Nat.cast_succ]
  ring

theorem tight_pair {s t : ℝ} (hs : s ∈ unit) (ht : t ∈ unit)
    (l : |W m v - (amount m a+X m w)| ≤ tol)
    (r : |W m w-amount m b| ≤ tol) :
    |W m v*s-X m w*s+W m w*t-credit m a b s t| ≤ 2*tol := by
  have p := abs_le.mp (tight_mul l hs.1 hs.2)
  have q := abs_le.mp (tight_mul r ht.1 ht.2)
  unfold credit
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]


end
end Prophet58.Turn
