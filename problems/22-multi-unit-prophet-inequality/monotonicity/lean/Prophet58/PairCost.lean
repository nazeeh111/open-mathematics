import Prophet58.PairQuadratic

/-! Backward induction with one and two outstanding selections. -/
namespace Prophet58.Pair
noncomputable section
variable {m b : ℕ} {y cap : ℝ} {t : Tree}

def horizon (m : ℕ) : ℝ := (m:ℝ)+4

theorem pos (m : ℕ) : 0 < horizon m := by unfold horizon; positivity

variable (P : Curves)

theorem bound_nn {F : ℝ → ℝ} (hn : ∀ x, 0 ≤ x → 0 ≤ F x) (m b : ℕ) (y : ℝ) :
    0 ≤ bound F (horizon m) b y :=
  add_nonneg (square_nn _) (hn _ (time_mono (pos m) b).1)

theorem net_forced {F : ℝ → ℝ} (h0 : F 0 = 0) (m : ℕ) {j : ℝ}
    (hj : 1 ≤ j) (c y : ℝ) :
    net (horizon m) y (.forced j c) ≤ bound F (horizon m) 0 y := by
  simpa [net,cost,forced,sumFee,bound,instant,h0] using terminal (y := y) hj

theorem net_clip {w p z : ℝ} {s r : Tree} {b : ℕ}
    (hp : 0 < p) (hu : p < 1)
    (vl : Valid (m+2) cap (feedback m) (b+1) w s)
    (vr : Valid (m+2) cap (feedback m) b z r) (hw : w=0) (hz : z=0) (y : ℝ) :
    net (horizon m) y (.step p w z s r) ≤ 0 := by
  rw [net_step]
  have h := mix_mono hp.le hu.le (net_zero (pos m) vl hw) (net_zero (pos m) vr hz)
  simp only [mix,mul_zero,add_zero] at h
  unfold mix
  linarith only [h,fee_nn (pos m) p]

theorem last_cost (hm : 252 ≤ m) (v : Valid (m+2) cap (feedback m) b y t)
    (fit : Fits 1 b t) : net (horizon m) y t ≤ bound P.last (horizon m) b y := by
  induction v with
  | full => cases fit
  | forced =>
    cases fit
    exact net_forced P.zero.1 _ (by norm_num) _ _
  | @step b y p w s r hy hy' hp hc hu hf rule vl vr _ hr =>
    cases fit with
    | step _ _ _ fs fr =>
      rcases rule with e|⟨_,l,r'⟩
      · let g := 1+feedback m w-w
        let x := feedback m w-(b:ℝ)
        have a : 0 ≤ g := jump vl.range.1 vl.range.2
        have u : y-(↑(b+1:ℕ):ℝ)=x-p*g := by
          rw [Nat.cast_succ,e,req_right]
          unfold x g
          ring
        have h := time_mono (pos m) b
        rw [net_step,net_empty fs,sub_le_iff_le_add]
        apply (mix_mono hp.le hu.le le_rfl (hr fr)).trans
        unfold bound
        rw [u]
        apply last_step hp.le hu.le a (fee_nn (pos m) p)
          (P.bounds _ (h.1.trans h.2)).1 (P.last_mono _ _ h.1 h.2)
        intro hx
        apply move P.last_move (pos m) hp.le a
        apply jump_clear hm vl.range.1 vl.range.2
        norm_num
        unfold x at hx
        linarith only [hx]
      · exact (net_clip hp hu vl vr l r' y).trans
          (bound_nn (fun x hx => (P.bounds x hx).1) _ _ _)

theorem first_cost (hm : 252 ≤ m) (v : Valid (m+2) cap (feedback m) b y t)
    (fit : Fits 2 b t) (hy : (b:ℝ) ≤ y) :
    net (horizon m) y t ≤ bound P.first (horizon m) b y := by
  induction v with
  | full => cases fit
  | forced =>
    cases fit
    exact net_forced P.zero.2 _ (by norm_num) _ _
  | @step b y p w s r _ _ hp hc hu hf rule vl vr _ hr =>
    cases fit with
    | step _ _ _ fs fr =>
      rcases rule with e|⟨_,l,r'⟩
      · let g := 1+feedback m w-w
        let x := feedback m w-(b:ℝ)
        have a : 0 ≤ g := jump vl.range.1 vl.range.2
        have u : y-(↑(b+1:ℕ):ℝ)=x-p*g := by
          rw [Nat.cast_succ,e,req_right]
          unfold x g
          ring
        have z : w-(↑(b+1:ℕ):ℝ) = x-g := by
          unfold x g
          rw [Nat.cast_succ]
          ring
        have h := time_mono (pos m) b
        have h0 : 0 ≤ x := by linarith only [hy,u,mul_nonneg hp.le a]
        have f : (b:ℝ) ≤ feedback m w := sub_nonneg.mp h0
        rw [net_step,sub_le_iff_le_add]
        apply (mix_mono hp.le hu.le (last_cost P hm vl fs) (hr fr f)).trans
        unfold bound
        rw [u,z]
        apply first_step hp.le hu.le (fee_nn (pos m) p) (P.bounds _ (h.1.trans h.2)).2.1
        apply move P.first_move (pos m) hp.le a
        apply jump_clear hm vl.range.1 vl.range.2
        norm_num
        linarith only [f]
      · exact (net_clip hp hu vl vr l r' y).trans
          (bound_nn (fun x hx => (P.bounds x hx).1.trans (P.bounds x hx).2.1) _ _ _)

theorem net_bound (hm : 252 ≤ m) (C : Calibration 1 m) :
    net (horizon m) (m+2) C.t ≤ (47/100)^2+727/2000 := by
  obtain ⟨Q⟩ := curves
  have h := first_cost Q hm C.valid C.fit (by push_cast;exact le_rfl)
  refine h.trans ?_
  rw [bound,square]
  push_cast
  rw [sub_self,zero_add]
  exact add_le_add le_rfl (Q.bounds _ (time_mono (pos m) _).1).2.2

end
end Prophet58.Pair
