import Direct.PeakUpper
import Direct.BandPredict

/-! Simulation with at most r final unrestricted tests, returning a weak uniform predictor. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

variable {I : Type} [DecidableEq I] {i : I}
  {f : Map I ℚ} {r d k : ℕ} {u : ℕ → ℕ}

/-- All splits are legal up to the final r levels of testing.
The bound is an upper bound on the number of exceptions along each path. -/
def lastLevels (u : ℕ → ℕ) (r : ℕ) (f : Map I ℚ) : UniformBarrier.Tree I → Prop
  | .leaf _ => True
  | .ask i l v => height (.ask i l v) ≤ r ∨
      permits u f i ∧ lastLevels u r (pin f i false) l ∧ lastLevels u r (pin f i true) v

def Predicts (u : ℕ → ℕ) (r d : ℕ) (f : Map I ℚ) :=
  ∃ L : UniformBarrier.Tree I, Accurate r f L ∧ lastLevels u r f L ∧ height L ≤ d

theorem more_depth (o : Predicts u r d f) (le : d ≤ k) : Predicts u r k f := by
  obtain ⟨T,e,g,h⟩ := o
  exact ⟨T,e,g,h.trans le⟩

theorem combine (h : permits u f i)
    (l : Predicts u r d (pin f i false)) (rgt : Predicts u r d (pin f i true)) :
    Predicts u r (d+1) f := by
  obtain ⟨P,x,y,z⟩ := l
  obtain ⟨Q,a,b,c⟩ := rgt
  have given := h
  obtain ⟨S,m,ne,s⟩ := given
  have old : Legal (u S.card) f i :=
    ⟨S,m,ne,fun Y hY => (s _ hY).trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨i,m⟩))⟩
  exact ⟨.ask i P Q,x.combine a old,Or.inr ⟨h,y,b⟩,by rw [height];omega⟩

def endFrom (u : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => r+1
  | t+1 => u (endFrom u r t) + 1

theorem grows (u : ℕ → ℕ) (r t : ℕ) : 0 < endFrom u r t := by
  cases t <;> simp [endFrom]

theorem iter_weak (t r d : ℕ) (h : Monotone u) (hr : 0 < r)
    (T : UniformBarrier.Tree I) (ht : height T ≤ d)
    (b : Below (endFrom u r t) (observe ℚ T)) :
    Predicts u r (r+t*d) (observe ℚ T) := by
  induction t generalizing T with
  | zero =>
    rw [endFrom] at b
    obtain ⟨U,depth,good⟩ := base hr b
    refine ⟨U,good,?_,by simpa using depth⟩
    cases U
    · trivial
    exact Or.inl depth
  | succ t ih =>
    rw [endFrom] at b
    rw [Nat.succ_mul,← add_assoc]
    exact phase (P := Predicts u r) h more_depth combine d (endFrom u r t) (r+t*d)
      (grows _ _ _) ih d T T ht ht b (fun _ _ => rfl)

theorem prediction [Fintype I] (T : UniformBarrier.Tree I) (t r : ℕ)
    (h : Monotone u) (hr : 0 < r) (hd : height T < endFrom u r t) :
    ∃ L : UniformBarrier.Tree I, lastLevels u r (observe ℚ T) L ∧
      height L ≤ r+t*height T ∧ L.leaves ≤ 2^(r+t*height T) ∧
      2*(2:ℚ)^(Fintype.card I) ≤ 2^r * gap univ ∅ (observe ℚ T) L := by
  obtain ⟨L,a,g,l⟩ := iter_weak t r (height T) h hr T le_rfl
    ((depth_degree ℚ T).weaken hd)
  exact ⟨L,g,l,(count L).trans (Nat.pow_le_pow_right (by decide) l),
    by simpa using a univ ∅ (fun _ _ => subset_univ _) (by simp)⟩

theorem end_additive (r g t : ℕ) : endFrom (cutoff 0 g) r t = r+t*(g+1)+1 := by
  induction t with
  | zero => simp [endFrom]
  | succ t ih =>
    rw [endFrom,ih,cutoff]
    simp only [zero_mul,Nat.floor_zero,add_zero]
    ring

theorem end_geometric (r : ℕ) {h : ℝ} (hh : 0 ≤ h) (g t : ℕ) :
    (1+h/2)^t*(h*r+((g:ℝ)+1)) ≤ h*endFrom (cutoff h g) r t+((g : ℝ)+1) := by
  induction t with
  | zero =>
    rw [endFrom,pow_zero,one_mul]
    push_cast
    linarith
  | succ t ih =>
    let m := endFrom (cutoff h g) r t
    have step : (1+h/2)*m + ((g : ℝ)+1)/2 ≤ (cutoff h g m+1 : ℕ) := by
      unfold cutoff
      push_cast
      have lt := Nat.lt_floor_add_one (h*m)
      have a := Nat.cast_nonneg (α := ℝ) ⌊h*m⌋₊
      have b := Nat.cast_nonneg (α := ℝ) g
      linarith
    rw [pow_succ',mul_assoc,endFrom]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+h/2))
    have b := mul_le_mul_of_nonneg_left step hh
    change (1+h/2)*(h*m+(g+1 : ℝ)) ≤ h*(cutoff h g m+1 : ℕ)+(g+1 : ℝ)
    linarith


def weakEnough (h : ℝ) (r g t d : ℕ) :=
  (h = 0 ∧ d ≤ r+t*(g+1)) ∨
  h*d+((g : ℝ)+1) < (1+h/2)^t*(h*r+((g:ℝ)+1))

theorem weakStages {h : ℝ} {g t d : ℕ} (hh : 0 ≤ h) (s : weakEnough h r g t d) :
    d < endFrom (cutoff h g) r t := by
  rcases s with ⟨rfl,s⟩ | s
  · rw [end_additive]
    exact Nat.lt_succ_of_le s
  by_contra! b
  have b' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr b) hh
  linarith [end_geometric r hh g t]


theorem weak_upper [Fintype I] (T : UniformBarrier.Tree I)
    {h : ℝ} {g t : ℕ} (hh : 0 ≤ h) (hr : 0 < r) (steps : weakEnough h r g t (height T)) :
    ∃ L : UniformBarrier.Tree I, lastLevels (cutoff h g) r (observe ℚ T) L ∧
      height L ≤ r+t*height T ∧ L.leaves ≤ 2^(r+t*height T) ∧
      2*(2:ℚ)^(Fintype.card I) ≤ 2^r * gap univ ∅ (observe ℚ T) L :=
  prediction T t r (increasing g hh) hr (weakStages hh steps)

end Direct.Peak
