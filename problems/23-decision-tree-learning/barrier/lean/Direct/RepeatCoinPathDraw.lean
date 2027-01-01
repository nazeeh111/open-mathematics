import Direct.RepeatCoinPathFair

/-!
# Independent fair coins on all original vertices

Preassign a bit to every internal position of a complete tree down to
the cutoff. Some bits go unused. Averaging over these assignments gives
the fair recurrence, hence the weights used in the path inequalities.
-/

open UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut

def Draw : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × Draw d × Draw d

/-- Independently average the left assignment, the right assignment,
and the bit at the current node. -/
def mean : (d : ℕ) → (Draw d → ℝ) → ℝ
  | 0, f => f ()
  | d+1, f => mean d fun l => mean d fun r =>
    (f (false,l,r) + f (true,l,r)) / 2

theorem mean_const (d : ℕ) (c : ℝ) : mean d (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mean]
    simp only [show (c+c)/2 = c by ring,ih]

theorem mean_add (d : ℕ) (f g : Draw d → ℝ) :
    mean d (fun z => f z + g z) = mean d f + mean d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [mean,mean,mean]
    have split (a b c e : ℝ) :
        (a + b + (c + e))/2 = (a + c)/2 + (b + e)/2 := by ring
    simp only [split,ih]

theorem mean_half (d : ℕ) (f : Draw d → ℝ) :
    mean d (fun z => f z / 2) = mean d f / 2 := by
  have h := mean_add d (fun z => f z / 2) (fun z => f z / 2)
  have half (x : ℝ) : x/2 + x/2 = x := by ring
  simp only [half] at h
  linarith only [h]

theorem mean_left (d : ℕ) (f : Draw d → ℝ) :
    mean (d+1) (fun z => f z.2.1) = mean d f := by
  rw [mean]
  simp only [show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring,mean_const]

theorem mean_right (d : ℕ) (g : Draw d → ℝ) :
    mean (d+1) (fun z => g z.2.2) = mean d g := by
  rw [mean]
  simp only [show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring,mean_const]

theorem mean_coin (d : ℕ) (f g : Draw d → ℝ) :
    mean (d+1) (fun z => if z.1 then g z.2.2 else f z.2.1) =
      (mean d f + mean d g)/2 := by
  rw [mean]
  simp only [Bool.false_eq_true,↓reduceIte,mean_half,mean_add,mean_const]

theorem exists_le_mean (d : ℕ) (f : Draw d → ℝ) : ∃ z, f z ≤ mean d f := by
  induction d with
  | zero => exact ⟨(),le_rfl⟩
  | succ d ih =>
    let a (l r : Draw d) := (f (false,l,r) + f (true,l,r)) / 2
    obtain ⟨l,hl⟩ := ih (fun l => mean d (a l))
    obtain ⟨r,hr⟩ := ih (a l)
    have le : (f (false,l,r) + f (true,l,r))/2 ≤ mean (d+1) f := hr.trans hl
    by_cases h : f (false,l,r) ≤ mean (d+1) f
    · exact ⟨_,h⟩
    exact ⟨(true,l,r),by linarith only [le,h]⟩

variable {I : Type} [DecidableEq I]

/-- Joint cost for one fixed choice of all promoted children. -/
def realized (g : Entry I → ℝ) :
    (d : ℕ) → DT I → Plan I → List Bool → Face I → ℕ → Draw d → ℝ
  | 0, _, _, _, _, _, _ => 0
  | _+1, .leaf _, _, _, _, _, _ => 0
  | d+1, .ask i l r, p, q, F, j, z =>
    match p q F i with
    | .keep =>
      match F i with
      | none =>
        realized g d l p (q ++ [false]) (pin F i false) j z.2.1 +
        realized g d r p (q ++ [true]) (pin F i true) j z.2.2
      | some false => realized g d l p (q ++ [false]) F j z.2.1
      | some true => realized g d r p (q ++ [true]) F j z.2.2
    | .skip bill =>
      (if bill then g ⟨q,F,i,j⟩ else 0) +
      (if z.1 then realized g d r p (q ++ [true]) F (j+1) z.2.2
       else realized g d l p (q ++ [false]) F (j+1) z.2.1)

theorem mean_realized (g : Entry I → ℝ) (d : ℕ) (t : DT I)
    (p : Plan I) (q : List Bool) (F : Face I) (j : ℕ) :
    mean d (realized g d t p q F j) = fairCost g d t p q F j := by
  induction d generalizing t q F j with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf => exact mean_const (d+1) 0
    | ask i l r =>
      change mean (d+1) (fun z => realized g (d+1) (.ask i l r) p q F j z) = _
      simp only [realized,fairCost]
      cases p q F i with
      | keep =>
        cases F i with
        | none => rw [mean_add,mean_left,mean_right,ih,ih]
        | some b =>
          cases b
          · rw [mean_left,ih]
          rw [mean_right,ih]
      | skip bill => rw [mean_add,mean_const,mean_coin,ih,ih]

theorem exact_average (g : Entry I → ℝ) (D : ℕ) (t : DT I) (p : Plan I) :
    mean D (realized g D t p [] blank 0) = charge (billed D t p) g := by
  rw [mean_realized,fairCost_eq]

end Direct.Repetition.CoinPath
