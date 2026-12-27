import Lag.Across

/-! Comparison with every admissible tree under the cutoff. -/
namespace Prophet58.Lag
noncomputable section
open Coin
set_option maxHeartbeats 950000

theorem proportion {a x b : ℝ} (h : a ≤ x) (s : x ≤ b) (r : a < b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  have u := sub_pos.mpr r
  refine ⟨(b-x)/(b-a),div_nonneg (sub_nonneg.mpr s) u.le,
    (div_le_one u).mpr (by linarith only [h]),?_⟩
  unfold mix
  field_simp
  ring

theorem lower_mix {p q A B : ℝ} (a : 0 < q) (b : p ≤ 1-q)
    (h : 0 ≤ A) (c : mix (1-q) A B ≤ 0) : mix p A B ≤ 0 := by
  have k : B ≤ A := by
    apply le_of_mul_le_mul_left _ a
    unfold mix at c
    linarith only [c,h]
  have t := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr k)
  unfold mix at c ⊢
  linarith only [t,c]

namespace Mesh
variable {m b : ℕ} (G : Mesh m) {w p y cap : ℝ} {T : Tree}

theorem action (b : ℕ) (hw : 0 ≤ w) (hu : w < (m:ℝ)+2)
    (hp : p ≤ 1-G.q) (a : 0 ≤ y) (d : y < (m:ℝ)+2)
    (e : y=req p w (feedback m w)) :
    mix p (G.price (b+1) w) (G.price b (feedback m w)) ≤ G.price (b+1) y := by
  obtain ⟨i,l,r⟩ := G.cell hw hu
  obtain ⟨t,ht,tu,f⟩ := proportion l r.le (G.strict (Nat.lt_succ_self _))
  have k : mix (1-G.q) (G.leftgap b i w) (G.rightgap b i (feedback m w)) ≤ 0 := by
    rw [G.from_left b l r.le f]
    have s := mul_le_mul_of_nonneg_left (G.from_right b l r.le ht tu f) G.hp.le
    have h := congrArg (fun u : ℝ => t*u) (G.start_zero b i)
    dsimp only at h
    unfold mix at h ⊢
    linarith only [s,h]
  have A := (G.ordered_price (b+1)).1
  have c := lower_mix G.hp hp (sub_nonneg.mpr (G.support _ A hw hu (i+1))) k
  apply le_trans _ (G.support _ A a d (i+1))
  unfold leftgap rightgap line mix at c
  rw [e]
  unfold line req mix
  linarith only [c]

theorem walk (h : cap ≤ 1-G.q)
    (v : Valid (m+2) cap (feedback m) b y T) (u : y < (m:ℝ)+2) :
    cost y T ≤ G.price b y := by
  induction v with
  | full hy => rw [cost]; exact G.nonnegative _ hy u
  | forced hy => rw [cost,G.boundary hy u]
  | @step b y p w s r hy _ hp pc hp1 hz rule vl vr il ir =>
    rw [cost]
    rcases rule with e|⟨_,x,z⟩
    · have l : w < (m:ℝ)+2 := by
        have k := mul_nonneg (sub_nonneg.mpr hp1.le) (Pair.jump vl.range.1 vl.range.2)
        rw [e,req_left] at u
        linarith only [k,u]
      exact (mix_mono hp.le hp1.le (il l) (ir (by linarith only [hz]))).trans
        (G.action b vl.range.1 l (pc.trans h) hy u e)
    · simp only [zero_cost vl x,zero_cost vr z,mix,mul_zero,add_zero]
      exact G.nonnegative _ hy u

theorem leave (h : cap ≤ 1-G.q)
    (v : Valid (m+2) cap (feedback m) b y T)
    (e : y=(m:ℝ)+2) (c : b ≠ 0) :
    cost y T ≤ G.price (b-1) ((m:ℝ)+1) := by
  induction v with
  | full =>
    rw [cost]
    exact G.nonnegative _ (by positivity) (by linarith)
  | forced => exact (c rfl).elim
  | @step b y p w s r _ _ hp _ hp1 hz rule vl vr il _ =>
    rw [cost,Nat.add_sub_cancel]
    have k : w = (m:ℝ)+2 := by
      rcases rule with a|⟨a,_⟩
      · apply le_antisymm vl.range.2
        apply le_of_mul_le_mul_left _ hp
        unfold req mix at a
        linarith only [e,a,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hp1.le)]
      · linarith only [a,e,hp,Nat.cast_nonneg (α:=ℝ) m]
    have j : feedback m w = (m:ℝ)+1 := by
      rw [k]
      simpa [takeMass,passMass] using feedback_at m (show (0:ℝ) ≤ 1 by norm_num)
    have a := il k (Nat.succ_ne_zero _)
    rw [Nat.add_sub_cancel] at a
    have d := G.walk h vr (by linarith only [hz])
    rw [j] at d ⊢
    apply (mix_mono hp.le hp1.le a d).trans
    unfold mix
    exact le_of_eq (by ring)

end Mesh
end
end Prophet58.Lag
