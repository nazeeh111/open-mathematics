import Lag.Mesh
import Prophet58.CoinFactor

/-! A polynomial-valued interpolation. Each cell uses a mixture
of the two laws at the children of its right endpoint. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Classical Polynomial Coin

variable {m : ℕ} (G : Mesh m) {i j : ℕ} {u v : ℝ}

def fraction (i : ℕ) (u : ℝ) := (u-G.x i)/G.g i

theorem len (a : G.x i ≤ u) (b : u ≤ G.x (i+1)) :
    0 ≤ G.fraction i u ∧ G.fraction i u ≤ G.q :=
  ⟨div_nonneg (sub_nonneg.mpr a) (G.pos i).le,(div_le_iff₀ (G.pos i)).mpr
    (by linarith only [b,G.move i])⟩

theorem position (i : ℕ) (u : ℝ) : G.fraction i u*G.g i = u-G.x i :=
  div_mul_cancel₀ _ (G.pos i).ne'

theorem mean (i : ℕ) (u : ℝ) :
    u = (1-G.fraction i u)*G.x i+G.fraction i u*(G.z i+1) := by
  have r := G.position i u
  rw [G.gap] at r
  linarith only [r]

def stage (H : Mesh m) : ℕ → ℝ → ℝ[X]
  | 0, _ => 1
  | n+1, y =>
    if y ≤ H.x n then stage H n y else
      transition (H.fraction n y) (stage H n (H.x n)) (stage H n (H.z n))

theorem stable (a : i ≤ j) (b : u ≤ G.x i) : G.stage j u = G.stage i u := by
  induction j,a using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [stage,if_pos (b.trans (G.strict.monotone h)),ih]

def law (u : ℝ) : ℝ[X] :=
  if h : ∃ i, u ≤ G.x i then G.stage (Nat.find h) u else 1

theorem at_stage (a : u ≤ G.x i) : G.law u = G.stage i u := by
  have b : ∃ j, u ≤ G.x j := ⟨i,a⟩
  rw [law,dif_pos b]
  exact (G.stable (Nat.find_min' b a) (Nat.find_spec b)).symm

theorem initial : G.law 0 = 1 := by
  rw [G.at_stage G.start.ge,stage]

theorem equation (a : G.x i ≤ u) (b : u ≤ G.x (i+1)) :
    G.law u = transition (G.fraction i u) (G.law (G.x i)) (G.law (G.z i)) := by
  rcases a.eq_or_lt with h|h
  · rw [← h]
    simp [fraction,transition]
  · rw [G.at_stage b,stage,if_neg (not_le.mpr h),G.at_stage (le_refl (G.x i)),
      G.at_stage (G.back i).2]

theorem end_point (i : ℕ) :
    G.law (G.x (i+1)) = transition G.q (G.law (G.x i)) (G.law (G.z i)) := by
  have e : G.fraction i (G.x (i+1)) = G.q :=
    mul_right_cancel₀ (G.pos i).ne' (by rw [G.position,G.move];ring)
  rw [G.equation (G.strict.monotone (Nat.le_succ i)) le_rfl,e]

def normalized (u : ℝ) := mass (G.law u) = 1 ∧ drift (G.law u) = u

theorem on_prefix (i : ℕ) (a : 0 ≤ u) (b : u ≤ G.x i) : G.normalized u := by
  induction i generalizing u with
  | zero =>
    have e : u = 0 := le_antisymm (b.trans_eq G.start) a
    simp [normalized,e,initial,mass,drift,on_one,count]
  | succ i ih =>
    rcases le_total u (G.x i) with e|e
    · exact ih a e
    obtain ⟨s,t⟩ := ih (G.range i).1 le_rfl
    obtain ⟨l,r⟩ := ih (G.back i).1 (G.back i).2
    have d := combined _ s l t r (G.mean i u)
    rw [normalized,G.equation e b]
    exact ⟨d.1,d.2.1⟩

theorem moments (a : 0 ≤ u) (b : u < (m:ℝ)+2) : G.normalized u := by
  obtain ⟨i,t⟩ := G.past a b
  exact G.on_prefix i a t.le

def var (u : ℝ) := centered (G.law u) u

theorem variance_step (a : G.x i ≤ u) (b : u ≤ G.x (i+1)) :
    G.var u = (1-G.fraction i u)*G.var (G.x i) +
      G.fraction i u*G.var (G.z i) + G.fraction i u*(1-G.fraction i u)*G.g i^2 := by
  obtain ⟨s,t⟩ := G.on_prefix i (G.range i).1 le_rfl
  obtain ⟨l,r⟩ := G.on_prefix i (G.back i).1 (G.back i).2
  unfold var
  rw [G.equation a b,G.gap]
  exact (combined _ s l t r (G.mean i u)).2.2

end
end Prophet58.Lag.Mesh
