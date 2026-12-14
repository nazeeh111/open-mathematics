import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The affine interpolant of a sequence preserves any lower
slope bound available throughout the interval traversed. -/

namespace Prophet58.Pair
noncomputable section

def interp (f : ℕ → ℝ) (s : ℝ) : ℝ :=
  let i := ⌊s⌋₊
  f i + (s-i)*(f (i+1)-f i)

theorem linear (f : ℕ → ℝ) (m : ℝ) (s : ℝ) :
    interp (fun i => f i - m*i) s = interp f s - m*s := by
  simp only [interp,Nat.cast_succ]
  ring

theorem diff (f g : ℕ → ℝ) (s : ℝ) :
    interp (fun i => f i - g i) s = interp f s - interp g s := by
  simp only [interp]
  ring

theorem interp_zero (f : ℕ → ℝ) : interp f 0 = f 0 := by simp [interp]

theorem bracket {f : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : f ⌊s⌋₊ ≤ f (⌊s⌋₊+1)) :
    f ⌊s⌋₊ ≤ interp f s ∧ interp f s ≤ f (⌊s⌋₊+1) := by
  have p := mul_nonneg (sub_nonneg.mpr (Nat.floor_le hs)) (sub_nonneg.mpr h)
  have q := mul_nonneg (sub_nonneg.mpr (Nat.lt_floor_add_one s).le) (sub_nonneg.mpr h)
  simp only [interp]
  constructor <;> linarith only [p,q]

theorem piece_inc {f : ℕ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ i : ℕ, (i:ℝ) ≤ t → f i ≤ f (i+1)) :
    interp f s ≤ interp f t := by
  have ht := hs.trans hst
  have a := Nat.floor_le hs
  have b := Nat.floor_le ht
  have c := hp _ (a.trans hst)
  rcases (Nat.floor_mono hst).eq_or_lt with e|e
  · simp only [interp,← e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub hst le_rfl) (sub_nonneg.mpr c))
  refine (bracket hs c).2.trans (le_trans ?_ (bracket ht (hp _ b)).1)
  have u : Monotone (fun i : ℕ => f (min i ⌊t⌋₊)) := by
    apply monotone_nat_of_le_succ
    intro i
    rcases lt_or_ge i ⌊t⌋₊ with x|x
    · rw [min_eq_left x.le,min_eq_left x]
      exact hp _ ((Nat.cast_le.mpr x.le).trans b)
    · rw [min_eq_right x,min_eq_right (Nat.le_succ_of_le x)]
  simpa only [min_self,min_eq_left (show ⌊s⌋₊+1 ≤ ⌊t⌋₊ from e)] using u (show ⌊s⌋₊+1 ≤ ⌊t⌋₊ from e)

theorem interp_mono {f : ℕ → ℝ} (hf : Monotone f) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : interp f s ≤ interp f t :=
  piece_inc hs hst (fun i _ => hf (Nat.le_succ i))

theorem positive_slope {f : ℕ → ℝ} {s t q : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ i : ℕ, (i:ℝ) ≤ t → q ≤ 1024*(f (i+1)-f i)) :
    (t-s)*q ≤ 1024*(interp f t-interp f s) := by
  have r : ∀ i : ℕ, (i:ℝ) ≤ t →
      f i-q/1024*i ≤ f (i+1)-q/1024*((i+1:ℕ):ℝ) := by
    intro i h
    rw [Nat.cast_succ]
    linarith only [hp i h]
  have u := piece_inc (f := fun i => f i-q/1024*i) hs hst r
  rw [linear,linear] at u
  linarith only [u]

theorem entry_le {f : ℕ → ℝ} (hf : Monotone f) {s : ℝ} {i : ℕ}
    (h : (i:ℝ) ≤ s) : f i ≤ interp f s := by
  have hs := (Nat.cast_nonneg i).trans h
  exact (hf (Nat.le_floor h)).trans (bracket hs (hf (Nat.le_succ _))).1

end
end Prophet58.Pair
