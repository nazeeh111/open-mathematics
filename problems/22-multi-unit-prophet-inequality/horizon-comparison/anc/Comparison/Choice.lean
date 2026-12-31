import Comparison.Packed

/-! Upper bounds for the two middle ordinates of a translated cell.
The bit operations propose a packed vector. Each of its entries is
bounded and checked against both inputs before it can be used. -/
namespace Prophet58.Support.Choice
open Channel Channel.Form

def unit : ℕ := 2^115
def mask : ℕ := 2*unit-1

def proposal (n : ℕ) (x y : Form) : ℕ :=
  let h := copies unit n
  let f := copies mask n
  let bit := ((h+x.p+y.q-(x.q+y.p)) &&& h) >>> 115
  let keep := bit*mask
  let a := (h+x.p-x.q) &&& keep
  let b := (h+y.p-y.q) &&& (f-keep)
  a ||| b

def signed (n u : ℕ) : Form :=
  ⟨u &&& copies mask n,copies unit n,mask⟩

def value (n : ℕ) (x y : Form) := signed n (proposal n x y)
def check (n : ℕ) (x y : Form) : Bool :=
  le n x (value n x y) && le n y (value n x y)

noncomputable section
def lane (u i : ℕ) : ℝ := ((digit u i &&& mask : ℕ):ℝ) - unit

theorem signed_ok (n u : ℕ) : Realizes n (signed n u) (lane u) := by
  intro _ i hi
  simp only [signed,lane,and_digit,copies_digit (show mask < radix by decide) hi,
    copies_digit (show unit < radix by decide) hi]
  exact ⟨Nat.and_le_right,by decide,trivial⟩

variable {n : ℕ} {x y : Form} {f g : ℕ → ℝ}

theorem sound (a : Realizes n x f) (b : Realizes n y g) (c : check n x y = true) :
    ∃ h : ℕ → ℝ, Realizes n (value n x y) h ∧ ∀ i < n, f i ≤ h i ∧ g i ≤ h i := by
  simp only [check,Bool.and_eq_true] at c
  have e : Realizes n (value n x y) (lane (proposal n x y)) := signed_ok _ _
  exact ⟨_,e,fun _ t => ⟨a.compare e c.1 t,b.compare e c.2 t⟩⟩

end
end Prophet58.Support.Choice
