import Prophet58.CoinGrid
import Prophet58.CoinFactor

/-! The rounding recursion yields a normalized polynomial of mean equal
to the grid coordinate. Its ratios exclude all nonreal zeros. -/
namespace Prophet58.Coin.Grid
noncomputable section
open Polynomial

variable {m : ℕ} (G : Grid m) {i j : ℕ}

def x (i : ℕ) := (i:ℝ)*G.δ

theorem x_zero : G.x 0 = 0 := by simp [x]
theorem x_next (i : ℕ) : G.x (i+1) = G.x i+G.δ := by simp [x,add_mul]
theorem x_top : G.x G.N = m+2 := G.last

theorem x_pos (i : ℕ) : 0 ≤ G.x i :=
  mul_nonneg (Nat.cast_nonneg _) G.hp.le

theorem inc (e : i ≤ j) : G.x i ≤ G.x j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) G.hp.le

theorem x_bound (e : i ≤ G.N) : G.x i ≤ m+2 := (G.inc e).trans_eq G.x_top

theorem first : 0 < G.N := by
  have h := G.last
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at h
  linarith only [h,Nat.cast_nonneg (α := ℝ) m]

def gap (i : ℕ) := 1+G.x (G.L (i+1)) - G.x (i+1)
def width (i : ℕ) := 1+G.x (G.L (i+1)) - G.x i
def chance (i : ℕ) := G.δ / G.width i

theorem gap_nonneg (e : i < G.N) : 0 ≤ G.gap i := by
  have t := G.jump i e
  rw [gap,x,x,Nat.cast_succ]
  exact sub_nonneg.mpr t

theorem width_eq (i : ℕ) : G.width i = G.gap i+G.δ := by
  rw [width,gap,x_next];ring

theorem width_pos (e : i < G.N) : 0 < G.width i :=
  (add_pos_of_nonneg_of_pos (G.gap_nonneg e) G.hp).trans_eq (G.width_eq i).symm

theorem prob (e : i < G.N) : 0 ≤ G.chance i ∧ G.chance i ≤ 1 := by
  have u := G.width_pos e
  rw [chance]
  refine ⟨div_nonneg G.hp.le u.le,(div_le_one u).mpr ?_⟩
  rw [width_eq]
  exact le_add_of_nonneg_left (G.gap_nonneg e)

theorem normalize (e : i < G.N) : G.chance i*G.width i = G.δ :=
  div_mul_cancel₀ _ (G.width_pos e).ne'

theorem next_mean (e : i < G.N) :
    G.x (i+1) = (1-G.chance i)*G.x i+G.chance i*(G.x (G.L (i+1))+1) := by
  have d := G.normalize e
  unfold width at d
  rw [x_next]
  linarith only [d]

def pgf (T : Grid m) : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => transition (T.chance i) (pgf T i) (pgf T (T.L (i+1)))
termination_by i => i
decreasing_by
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_le (T.lag i)

def variance (i : ℕ) := centered (G.pgf i) (G.x i)
def premium (b i : ℕ) := expect (above b) (G.pgf i)

theorem moments (e : i ≤ G.N) :
    mass (G.pgf i) = 1 ∧ drift (G.pgf i) = G.x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [pgf,mass,drift,count,on_one,x_zero]
    | succ i =>
      obtain ⟨v,w⟩ := ih i (by omega) (by omega)
      obtain ⟨a,b⟩ := ih _ (Nat.lt_succ_of_le (G.lag i)) ((G.lag i).trans (by omega))
      rw [pgf]
      have d := combined _ v a w b (G.next_mean e)
      exact ⟨d.1,d.2.1⟩

theorem variance_step (e : i < G.N) :
    G.variance (i+1) =
      (1-G.chance i)*G.variance i+G.chance i*G.variance (G.L (i+1)) +
      G.δ*G.gap i := by
  obtain ⟨a,b⟩ := G.moments e.le
  obtain ⟨u,v⟩ := G.moments ((G.lag i).trans e.le)
  have z := (combined _ a u b v (G.next_mean e)).2.2
  rw [variance,pgf,z]
  have cc : G.chance i*(1-G.chance i)*(1+G.x (G.L (i+1))-G.x i)^2 =
      G.δ*G.gap i := by
    change G.chance i*(1-G.chance i)*G.width i ^ 2 = _
    rw [show G.gap i=G.width i-G.δ by linarith only [G.width_eq i],← G.normalize e]
    ring
  rw [cc]
  rfl

theorem real_roots (e : i ≤ G.N) : excludes (G.pgf i) := by
  intro z hz
  let Z := fun j => (G.pgf j).eval₂ Complex.ofRealHom z
  have q : Z 0=1 := by simp [Z,pgf]
  have a : ∀ j, j < G.N → G.L j ≤ G.L (j+1) := fun j h => (G.order j h).1
  refine (ratios Z G.L G.N hz q a (fun j _ => G.lag j) ?_ i e).1
  intro j hj
  refine ⟨G.chance j,(G.prob hj).1,(G.prob hj).2,?_⟩
  unfold Z
  rw [pgf,transition,eval₂_add,eval₂_mul,eval₂_mul,eval₂_mul,eval₂_X,eval₂_C,eval₂_C]
  rfl

end
end Prophet58.Coin.Grid
