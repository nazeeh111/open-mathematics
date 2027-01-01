import CellPeriods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
The southwest transform on an explicit rectangular board has diagonal
one. Its values determine the signed array even if some prescribed
pieces overlap. Products of one-dimensional interval indicators give
the contribution of each rectangle.
-/
namespace PalletLoading.Cells

open Finset
noncomputable section

variable {a b x y p q W H u v : ℕ}

def weight (a b x p : ℕ) : ℤ := reach a b x p - reach a b x (p+1)

theorem above (a b : ℕ) (h : x < p) : weight a b x p = 0 := by
  rw [weight,reach_zero a b h,reach_zero a b (show x < p+1 by omega)]
  omega

theorem diagonal (a b x : ℕ) : weight a b x x = 1 := by
  rw [weight,reach_diag,reach_zero a b (show x < x+1 by omega)]
  omega

def slide (a b W x : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range W, weight a b x i * f i

theorem slide_add (a b W x : ℕ) (f g : ℕ → ℤ) :
    slide a b W x (fun i => f i + g i) = slide a b W x f + slide a b W x g := by
  simp only [slide,mul_add,sum_add_distrib]

theorem slide_sub (a b W x : ℕ) (f g : ℕ → ℤ) :
    slide a b W x (fun i => f i - g i) = slide a b W x f - slide a b W x g := by
  simp only [slide,mul_sub,sum_sub_distrib]

theorem slide_zero {f : ℕ → ℤ} (hz : ∀ x < W, slide a b W x f = 0) :
    ∀ i < W, f i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have s := hz i hi
    unfold slide at s
    rw [sum_eq_single i,diagonal,one_mul] at s
    · exact s
    · intro j hj ne
      rcases lt_or_gt_of_ne ne with h|h
      · rw [ih j h (mem_range.mp hj),mul_zero]
      · rw [above a b h,zero_mul]
    · exact fun e => False.elim (e (mem_range.mpr hi))

theorem slide_unique {f g : ℕ → ℤ} (hz : ∀ x < W, slide a b W x f = slide a b W x g) :
    ∀ i < W, f i = g i := by
  have h : ∀ x < W, slide a b W x (fun i => f i - g i) = 0 := by
    intro x hx
    rw [slide_sub,hz x hx,sub_self]
  exact fun i hi => sub_eq_zero.mp (slide_zero h i hi)

def tailStep (p i : ℕ) : ℤ := if p ≤ i then 1 else 0
def inStrip (p u i : ℕ) : ℤ := if p ≤ i ∧ i < p+u then 1 else 0

theorem strip_diff (p u : ℕ) :
    inStrip p u = fun i => tailStep p i - tailStep (p+u) i := by
  funext i
  unfold inStrip tailStep
  split_ifs <;> omega

theorem slide_step (a b x : ℕ) (h : p ≤ W) :
    slide a b W x (tailStep p) = reach a b x p - reach a b x W := by
  induction W with
  | zero =>
    have e : p = 0 := by omega
    simp [slide,e]
  | succ n ih =>
    by_cases hp : p ≤ n
    · rw [slide,sum_range_succ,show tailStep p n = 1 from if_pos hp,mul_one,←slide,ih hp,weight]
      omega
    · have hp' : p = n+1 := by omega
      subst p
      rw [sub_self]
      apply sum_eq_zero
      intro i hi
      rw [tailStep,if_neg (by have := mem_range.mp hi; omega),mul_zero]

theorem slide_strip (a b x : ℕ) (h : p+u ≤ W) :
    slide a b W x (inStrip p u) = reach a b x p - reach a b x (p+u) := by
  rw [strip_diff,slide_sub,slide_step _ _ _ (by omega),slide_step _ _ _ h]
  omega

abbrev Board := ℕ → ℕ → ℤ

def moment (a b W H x y : ℕ) (f : Board) : ℤ :=
  slide a b W x (fun i => slide a b H y (f i))

def Agree (W H : ℕ) (f g : Board) : Prop := ∀ i < W, ∀ j < H, f i j = g i j

/-- The transform is injective on a window. -/
theorem triangular {f g : Board}
    (hz : ∀ x < W, ∀ y < H, moment a b W H x y f = moment a b W H x y g) :
    Agree W H f g := by
  intro i hi
  apply slide_unique (a:=a) (b:=b)
  intro y hy
  exact slide_unique (a:=a) (b:=b) (f:=fun u => slide a b H y (f u))
    (g:=fun u => slide a b H y (g u)) (fun x hx => hz x hx y hy) i hi

theorem moment_congr {f g : Board} (e : Agree W H f g) (a b x y : ℕ) :
    moment a b W H x y f = moment a b W H x y g := by
  unfold moment slide
  apply sum_congr rfl
  intro i hi
  apply congrArg (fun t : ℤ => weight a b x i * t)
  apply sum_congr rfl
  intro j hj
  rw [e i (mem_range.mp hi) j (mem_range.mp hj)]

theorem moment_add (a b W H x y : ℕ) (f g : Board) :
    moment a b W H x y (fun i j => f i j + g i j) =
      moment a b W H x y f + moment a b W H x y g := by
  simp only [moment,slide_add]

theorem moment_sub (a b W H x y : ℕ) (f g : Board) :
    moment a b W H x y (fun i j => f i j - g i j) =
      moment a b W H x y f - moment a b W H x y g := by
  simp only [moment,slide_sub]

def rect (p q u v : ℕ) : Board := fun i j => inStrip p u i * inStrip q v j

theorem rectangle (a b x y : ℕ) (hp : p+u ≤ W) (hq : q+v ≤ H) :
    moment a b W H x y (rect p q u v) =
    (reach a b x p - reach a b x (p+u)) * (reach a b y q - reach a b y (q+v)) := by
  rw [←slide_strip a b x hp,←slide_strip a b y hq]
  unfold moment rect slide
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem tileA (cop : a.Coprime b) (smx : x < a*b) (smy : y < a*b)
    (hp : p+b ≤ W) (hq : q+a ≤ H) :
    moment a b W H x y (rect p q b a) = hit a x p * hit b y q := by
  rw [rectangle a b x y hp hq,reach_diff cop smx,reach_other cop smy]

theorem tileB (cop : a.Coprime b) (smx : x < a*b) (smy : y < a*b)
    (hp : p+a ≤ W) (hq : q+b ≤ H) :
    moment a b W H x y (rect p q a b) = hit b x p * hit a y q := by
  rw [rectangle a b x y hp hq,reach_other cop smx,reach_diff cop smy]

end
end PalletLoading.Cells
