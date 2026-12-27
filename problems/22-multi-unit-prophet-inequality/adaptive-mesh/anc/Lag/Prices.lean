import Lag.Curve

/-! The expected positive parts are piecewise affine in the state. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Coin

variable {m : ℕ} (G : Mesh m) {i j : ℕ} {u : ℝ}

def price (b : ℕ) (u : ℝ) := expect (above b) (G.law u)

def slope : ℕ → ℕ → ℝ
  | 0, _ => 1
  | b+1, i => (G.price b (G.z i)-G.price (b+1) (G.x i))/G.g i

def line (b i : ℕ) (u : ℝ) := G.price b (G.x i)+(u-G.x i)*G.slope b i

theorem price_zero (b : ℕ) : G.price b 0 = 0 := by rw [price,initial,on_one,above_dirac]

theorem boundary (a : 0 ≤ u) (d : u < (m:ℝ)+2) : G.price 0 u = u := by
  rw [price,show above 0=count by funext n; exact above_zero n]
  exact (G.moments a d).2

theorem derived (b i : ℕ) :
    G.g i * G.slope (b+1) i = G.price b (G.z i)-G.price (b+1) (G.x i) := by
  rw [slope,mul_div_cancel₀ _ (G.pos i).ne']

theorem segment (b : ℕ) (a : G.x i ≤ u) (d : u ≤ G.x (i+1)) :
    G.price b u = G.line b i u := by
  cases b with
  | zero =>
    rw [line,slope,G.boundary ((G.range i).1.trans a) (d.trans_lt (G.range (i+1)).2),
      G.boundary (G.range i).1 (G.range i).2]
    ring
  | succ b =>
    have h : G.price (b+1) u =
        (1-G.fraction i u)*G.price (b+1) (G.x i)+G.fraction i u*G.price b (G.z i) := by
      unfold price
      rw [G.equation a d,recursion]
    have e := congrArg (fun z : ℝ => G.fraction i u*z) (G.derived b i)
    dsimp only at e
    rw [← mul_assoc,G.position] at e
    rw [line]
    linarith only [h,e]

theorem ends (b i : ℕ) :
    G.price b (G.x (i+1)) = G.price b (G.x i)+(G.x (i+1)-G.x i)*G.slope b i :=
  G.segment b (G.strict.monotone (Nat.le_succ i)) le_rfl

theorem joins (b i : ℕ) (u : ℝ) :
    G.line b (i+1) u - G.line b i u =
    (u-G.x (i+1))*(G.slope b (i+1)-G.slope b i) := by
  unfold line
  rw [G.ends b i]
  ring

theorem support (b : ℕ) (h : Monotone (G.slope b))
    (a : 0 ≤ u) (d : u < (m:ℝ)+2) (j : ℕ) : G.line b j u ≤ G.price b u := by
  obtain ⟨i,l,r⟩ := G.cell a d
  rw [G.segment b l r.le]
  rcases le_total j i with e|e
  · clear r
    induction i,e using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      have t := (G.strict.monotone (Nat.le_succ i)).trans l
      apply (ih t).trans
      rw [← sub_nonneg,G.joins]
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (h (Nat.le_succ i)))
  · induction j,e using Nat.le_induction with
    | base => exact le_rfl
    | succ j l' ih =>
      apply le_trans _ ih
      rw [← sub_nonpos,G.joins]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (r.le.trans (G.strict.monotone (Nat.succ_le_succ l'))))
        (sub_nonneg.mpr (h (Nat.le_succ j)))

theorem tangent (b : ℕ) (h : Monotone (G.slope b))
    (a : 0 ≤ u) (d : u < (m:ℝ)+2) :
    ∃ s : ℝ, ∀ v, 0 ≤ v → v < (m:ℝ)+2 →
      G.price b u + (v-u)*s ≤ G.price b v := by
  obtain ⟨i,l,r⟩ := G.cell a d
  refine ⟨G.slope b i,fun v hv hu => ?_⟩
  have e := G.support b h hv hu i
  rw [G.segment b l r.le]
  unfold line at e ⊢
  linarith only [e]

end
end Prophet58.Lag.Mesh
