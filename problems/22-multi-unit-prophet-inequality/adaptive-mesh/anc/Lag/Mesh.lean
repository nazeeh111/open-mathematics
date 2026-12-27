import Prophet58.CoinGrid

/-! An adaptive mesh in the state of the deletion comparison.
The parameter q is the minimum probability of rejection. -/
namespace Prophet58.Lag
noncomputable section
open Coin

def jump (m : ℕ) (x : ℝ) := 1+feedback m x-x

variable {m : ℕ} {u v w : ℝ}

theorem jump_anti (h : 0 ≤ u) (a : u ≤ v) (b : v ≤ (m:ℝ)+2) :
    jump m v ≤ jump m u := by
  unfold jump
  linarith only [(feedback_order h a b).2]

theorem jump_le (h : 0 ≤ u) (a : u ≤ (m:ℝ)+2) : jump m u ≤ 1 := by
  simpa only [jump,feedback_zero,add_zero,sub_zero] using jump_anti le_rfl h a

theorem jump_sq (n : ℕ) (h : 0 ≤ u) :
    (1-u)^2 ≤ 1+((n:ℝ)+1)*u^(n+2)-((n:ℝ)+2)*u^(n+1) := by
  induction n with
  | zero => push_cast; exact le_of_eq (by ring)
  | succ n ih =>
    have t : 0 ≤ ((n:ℝ)+2)*u^(n+1)*(1-u)^2 := by positivity
    simp only [Nat.cast_succ,pow_succ] at ih t ⊢
    linarith only [ih,t]

theorem positive (h : 0 ≤ u) (a : u < (m:ℝ)+2) : 0 < jump m u := by
  obtain ⟨d,hd,e,f⟩ := Pair.chart _ h a.le
  have l : d < 1 := lt_of_le_of_ne hd.2 (fun r => by
    rw [r,one_pow,mul_one] at e
    exact a.ne e)
  unfold jump
  rw [f,e]
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr l) 2) (jump_sq m hd.1)

structure Mesh (m : ℕ) where
  q : ℝ
  hp : 0 < q
  hu : q < 1

namespace Mesh
variable (G : Mesh m) {i j : ℕ}

def knots (m : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => knots m q n+q*jump m (knots m q n)

def x (i : ℕ) := knots m G.q i

def z (i : ℕ) := feedback m (G.x i)
def g (i : ℕ) := jump m (G.x i)

theorem start : G.x 0 = 0 := rfl
theorem move (i : ℕ) : G.x (i+1) = G.x i + G.q*G.g i := rfl
theorem gap (i : ℕ) : G.g i = 1+G.z i-G.x i := rfl

theorem range (i : ℕ) : 0 ≤ G.x i ∧ G.x i < (m:ℝ)+2 := by
  induction i with
  | zero => rw [start]; exact ⟨le_rfl,by positivity⟩
  | succ i ih =>
    have h := positive ih.1 ih.2
    obtain ⟨t,ht,_,e⟩ := Pair.chart m ih.1 ih.2.le
    have b : feedback m (G.x i) ≤ (m:ℝ)+2-1 := by
      rw [e]
      exact (pass_range m ht).2
    rw [G.move,g]
    refine ⟨add_nonneg ih.1 (mul_pos G.hp h).le,?_⟩
    have v := mul_lt_of_lt_one_left h G.hu
    unfold jump at v ⊢
    linarith only [v,b]

theorem pos (i : ℕ) : 0 < G.g i := positive (G.range i).1 (G.range i).2
theorem g_le (i : ℕ) : G.g i ≤ 1 := jump_le (G.range i).1 (G.range i).2.le
theorem strict : StrictMono G.x := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [G.move]
  exact lt_add_of_pos_right _ (mul_pos G.hp (G.pos i))

theorem slope_bound (i : ℕ) : G.x (i+1) ≤ G.x i+G.q := by
  rw [G.move]
  exact add_le_add le_rfl (mul_le_of_le_one_right G.hp.le (G.g_le i))

theorem back (i : ℕ) : 0 ≤ G.z i ∧ G.z i ≤ G.x i := by
  refine ⟨(feedback_range (G.range i).1 (G.range i).2.le).1,?_⟩
  linarith only [G.gap i,G.g_le i]

theorem ordered : Monotone G.z := by
  intro i j ij
  exact (feedback_order (G.range i).1 (G.strict.monotone ij) (G.range j).2.le).1

theorem past (h : 0 ≤ u) (a : u < (m:ℝ)+2) : ∃ i, u < G.x i := by
  by_contra! e
  have b := mul_pos G.hp (positive h a)
  have f (i : ℕ) : (i:ℝ)*(G.q*jump m u) ≤ G.x i := by
    induction i with
    | zero => rw [Nat.cast_zero,zero_mul,start]
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,G.move]
      exact add_le_add ih (mul_le_mul_of_nonneg_left
        (jump_anti (G.range i).1 (e i) a.le) G.hp.le)
  obtain ⟨n,hn⟩ := exists_nat_gt (u/(G.q*jump m u))
  exact (not_lt.mpr ((f n).trans (e n))) ((div_lt_iff₀ b).mp hn)

theorem cell (h : 0 ≤ u) (a : u < (m:ℝ)+2) : ∃ i, G.x i ≤ u ∧ u < G.x (i+1) := by
  classical
  have b := G.past h a
  have v := Nat.find_spec b
  cases e : Nat.find b with
  | zero => rw [e,G.start] at v; exact (not_lt.mpr h v).elim
  | succ i =>
    refine ⟨i,le_of_not_gt (Nat.find_min b (show i < Nat.find b by omega)),?_⟩
    rwa [e] at v

end Mesh
end
end Prophet58.Lag
