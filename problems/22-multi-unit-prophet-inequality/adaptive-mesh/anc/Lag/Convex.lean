import Lag.Prices

/-! Consecutive slopes satisfy a weighted mean identity. -/
namespace Prophet58.Lag.Mesh
noncomputable section
open Coin
set_option maxHeartbeats 650000

variable {m : ℕ} (G : Mesh m) {i j b : ℕ} {u v : ℝ}

theorem origin (b : ℕ) : G.slope (b+1) 0 = 0 := by
  rw [slope,z,start,feedback_zero,G.price_zero,G.price_zero,sub_zero,zero_div]

theorem link (b i : ℕ) :
    G.g (i+1)*G.slope (b+1) (i+1) =
      (1-G.q)*G.g i*G.slope (b+1) i+G.price b (G.z (i+1))-G.price b (G.z i) := by
  have e := G.ends (b+1) i
  rw [G.move i] at e
  have k : G.price (b+1) (G.x (i+1)) = G.price (b+1) (G.x i)+
      G.q*G.g i*G.slope (b+1) i := by
    rw [G.move]
    linarith only [e]
  rw [G.derived b (i+1)]
  linarith only [k,G.derived b i]

theorem link_weight (i : ℕ) :
    G.g (i+1) = (1-G.q)*G.g i+(G.z (i+1)-G.z i) := by
  linarith only [G.move i,G.gap i,G.gap (i+1)]

def grows (b i : ℕ) : Prop := ∀ v, G.z i ≤ v → v < (m:ℝ)+2 →
    G.price b (G.z i)+(v-G.z i)*G.slope (b+1) i ≤ G.price b v

theorem first_rise (h : G.grows b i) : G.slope (b+1) i ≤ G.slope (b+1) (i+1) := by
  have a := h _ (G.ordered (Nat.le_succ i))
    ((G.back (i+1)).2.trans_lt (G.range (i+1)).2)
  apply le_of_mul_le_mul_left _ (G.pos (i+1))
  rw [G.link]
  have d := congrArg (fun r => r*G.slope (b+1) i) (G.link_weight i)
  dsimp only at d
  linarith only [a,d]

theorem across (h : G.grows b i) :
    G.price b (G.z i)+(G.z (i+1)-G.z i)*G.slope (b+1) (i+1) ≤
      G.price b (G.z (i+1)) := by
  have e := mul_le_mul_of_nonneg_left (G.first_rise h)
    (mul_nonneg (sub_nonneg.mpr G.hu.le) (G.pos i).le)
  have t := G.link b i
  rw [G.link_weight] at t
  linarith only [e,t]

theorem following (a : Monotone (G.slope b)) (h : G.grows b i) : G.grows b (i+1) := by
  intro v l r
  have k := G.across h
  rcases (G.ordered (Nat.le_succ i)).eq_or_lt with e|e
  · have t : G.slope (b+1) (i+1) = G.slope (b+1) i := by
      apply mul_left_cancel₀ (G.pos (i+1)).ne'
      rw [G.link,G.link_weight,e]
      ring
    rw [t,← e]
    exact h v (e.le.trans l) r
  obtain ⟨s,d⟩ := G.tangent b a (G.back (i+1)).1
    ((G.back _).2.trans_lt (G.range _).2)
  have p := d (G.z i) (G.back i).1 ((G.back _).2.trans_lt (G.range _).2)
  have t : G.slope (b+1) (i+1) ≤ s := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
    linarith only [k,p]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr l))).trans
    (d v ((G.back (i+1)).1.trans l) r)

theorem from_zero (b : ℕ) (a : Monotone (G.slope b)) : G.grows b 0 := by
  intro v l r
  have h := G.support b a ((G.back 0).1.trans l) r 0
  rw [line,start,G.price_zero] at h
  rw [G.origin,z,start,feedback_zero,G.price_zero]
  cases b with
  | zero =>
    rw [slope] at h
    linarith only [h,(G.back 0).1.trans l]
  | succ b =>
    rw [G.origin] at h
    linarith only [h]

theorem ordered_price (b : ℕ) : Monotone (G.slope b) ∧ ∀ i, G.grows b i := by
  induction b with
  | zero =>
    have a : Monotone (G.slope 0) := by intro i j _; rw [slope,slope]
    refine ⟨a,fun i => ?_⟩
    induction i with
    | zero => exact G.from_zero 0 a
    | succ i ih => exact G.following a ih
  | succ b ih =>
    have a : Monotone (G.slope (b+1)) := monotone_nat_of_le_succ (fun i => G.first_rise (ih.2 i))
    refine ⟨a,fun i => ?_⟩
    induction i with
    | zero => exact G.from_zero _ a
    | succ i it => exact G.following a it

theorem nonnegative (b : ℕ) (h : 0 ≤ u) (a : u < (m:ℝ)+2) : 0 ≤ G.price b u := by
  cases b with
  | zero => rw [G.boundary h a]; exact h
  | succ b =>
    have t := G.support _ (G.ordered_price (b+1)).1 h a 0
    simpa only [line,start,price_zero,origin,mul_zero,add_zero] using t

end
end Prophet58.Lag.Mesh
