import Prophet58.BoundaryGeomMix

/-! Expectations over a finite number of independent geometric blocks.
Only nonnegative nondecreasing functions are needed. All series are summable. -/
namespace Prophet58.Geom
noncomputable section

structure Increasing (f : ℝ → ℝ) : Prop where
  nn : ∀ t, 0 ≤ f t
  mono : Monotone f

theorem call_inc (x : ℝ) : Increasing (call x) :=
  ⟨fun _ => le_max_left _ _, fun _ _ a => max_le_max le_rfl (add_le_add le_rfl a)⟩

def pile (q : ℝ) (h : ℕ → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0,f => f 0
  | b+1,f => pile q h b (average q (h (b+1)) f)

def frozen (q : ℝ) (h : ℕ → ℝ) (b : ℕ) (x : ℝ) := pile q h b (call x)

variable {q w u : ℝ} {h : ℕ → ℝ} {f g a : ℝ → ℝ} (hq : 0 ≤ q) (hu : q < 1)
include hq hu

theorem sum_average (hw : 0 ≤ w) (hf : Increasing f) (t : ℝ) :
    HasSum (fun i => mass q i * f (t + w * jump q i)) (average q w f t) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun i => mul_nonneg (mass_nn hq hu i) (hf.nn _)) ?_
    ((mass_one hq hu).summable.mul_right (f (t+w*q))))
  intro i
  apply mul_le_mul_of_nonneg_left _ (mass_nn hq hu i)
  apply hf.mono
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu.le))) hw)

theorem average_inc (hw : 0 ≤ w) (hf : Increasing f) :
    Increasing (average q w f) := by
  constructor
  · intro x
    exact tsum_nonneg (fun i => mul_nonneg (mass_nn hq hu i) (hf.nn _))
  intro x y hxy
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left
    (hf.mono (add_le_add hxy le_rfl)) (mass_nn hq hu i))
    (sum_average hq hu hw hf x) (sum_average hq hu hw hf y)

theorem blocks (hw : ∀ b, 0 ≤ h (b+1)) (b : ℕ)
    (hf : Increasing f) (hg : Increasing g) (ha : Increasing a)
    (hedge : ∀ t, u*f t + (1-u)*g t ≤ a t) :
    u*pile q h b f + (1-u)*pile q h b g ≤ pile q h b a := by
  induction b generalizing f g a with
  | zero => exact hedge 0
  | succ b ih =>
    simp only [pile]
    apply ih (average_inc hq hu (hw b) hf)
      (average_inc hq hu (hw b) hg) (average_inc hq hu (hw b) ha)
    intro t
    refine hasSum_le ?_ (((sum_average hq hu (hw b) hf t).mul_left u).add
      ((sum_average hq hu (hw b) hg t).mul_left (1-u))) (sum_average hq hu (hw b) ha t)
    intro i
    dsimp only
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hedge (t+h (b+1)*jump q i)) (mass_nn hq hu i))
    exact le_of_eq (by ring)

theorem conditional (hw : ∀ b, 0 ≤ h (b+1)) (ha : 0 ≤ u) (hb : u ≤ q)
    (b : ℕ) (x : ℝ) :
    u*frozen q h (b+1) (x-(1-u)*h (b+1)) +
    (1-u)*frozen q h b (x+u*h (b+1)) ≤ frozen q h (b+1) x := by
  simp only [frozen,pile]
  exact blocks hq hu hw b (average_inc hq hu (hw b) (call_inc _)) (call_inc _)
    (average_inc hq hu (hw b) (call_inc _)) (first hq hu (hw b) ha hb x)

theorem stop (hw : ∀ b, 0 ≤ h (b+1)) (b : ℕ) (x : ℝ) :
    max 0 x ≤ frozen q h b x := by
  induction b with
  | zero => simp only [frozen,pile,call,add_zero,le_refl]
  | succ b ih =>
    apply ih.trans
    simpa only [zero_mul,zero_add,sub_zero,add_zero,one_mul] using
      conditional hq hu hw le_rfl hq b x

end
end Prophet58.Geom
