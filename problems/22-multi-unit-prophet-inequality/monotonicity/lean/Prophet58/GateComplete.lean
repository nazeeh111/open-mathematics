import Prophet58.GateCost

/-! The finite cutoff problem includes the action zero. There is no
pricing or constraint on the pooled law in this optimization. -/
namespace Prophet58.Gate
noncomputable section
open Set

/-- A possible expected payoff with j selections and b rejections left.
The rejection parameter of the feedback is M = m + 2. -/
inductive Pay (m : ℕ) (cap : ℝ) : ℕ → ℕ → ℝ → ℝ → Prop where
  | empty (b : ℕ) (y : ℝ) : Pay m cap 0 b y 0
  | endtime (j : ℕ) (y : ℝ) : Pay m cap (j+1) 0 y y
  | clip (j b : ℕ) {y p : ℝ} (hp : 0 ≤ p) (hc : p ≤ cap) (hy : y < 1-p) :
      Pay m cap (j+1) (b+1) y 0
  | node {j b : ℕ} {p w l r : ℝ}
      (hp : 0 ≤ p) (hc : p ≤ cap) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
      (sel : Pay m cap j (b+1) w l) (rej : Pay m cap (j+1) b (feedback m w) r) :
      Pay m cap (j+1) (b+1) (req p w (feedback m w)) (mix p l r)

theorem pay_bound {m j b : ℕ} {y cap z : ℝ}
    (pc : cap ≤ 1) (h : Pay m cap j b y z) :
    z ≤ value j (y-b) := by
  induction h with
  | empty b y => exact value_nonneg _ _
  | endtime j y => simpa only [Nat.cast_zero,sub_zero] using value_ge (j+1) y
  | clip => exact value_nonneg _ _
  | @node j b p w l r hp hc hw hu _ _ ih ir =>
    rw [Nat.cast_succ] at ih ⊢
    exact (mix_mono hp (hc.trans pc) ih ir).trans (step m j b hw hu hp)

theorem pay_exists (m j b : ℕ) {y cap : ℝ} (pc : 0 ≤ cap) (h : y ≤ (m:ℝ)+2) :
    ∃ z, Pay m cap j b y z := by
  induction j generalizing b y with
  | zero => exact ⟨0,.empty b y⟩
  | succ j outer =>
    induction b generalizing y with
    | zero => exact ⟨y,.endtime j y⟩
    | succ b inner =>
      by_cases hy : y < 1-0
      · exact ⟨0,.clip j b le_rfl pc hy⟩
      obtain ⟨d,hd,e⟩ := solve_incoming m (le_of_not_gt hy) h
      have hw := take_range m hd
      have hz := pass_range m hd
      obtain ⟨l,hl⟩ := outer (b+1) hw.2
      have ub : feedback m (takeMass m d) ≤ (m:ℝ)+2 := by
        rw [feedback_at m hd.1]
        linarith only [hz.2]
      obtain ⟨r,hr⟩ := inner ub
      refine ⟨mix 0 l r,?_⟩
      have eq : y = req 0 (takeMass m d) (feedback m (takeMass m d)) := by
        rw [feedback_at m hd.1]
        exact e.symm
      rw [eq]
      exact .node le_rfl pc hw.1 hw.2 hl hr

def attainable (k m : ℕ) (cap : ℝ) : Set ℝ :=
  {z | Pay m cap k (m+2) ((m:ℝ)+2) z}

theorem finite_bound (k m : ℕ) {cap : ℝ} (h0 : 0 ≤ cap) (h1 : cap ≤ 1) :
    (attainable k m cap).Nonempty ∧
    sSup (attainable k m cap) ≤ k*((k:ℝ)^k * Real.exp (-(k:ℝ))/(k.factorial:ℝ)) := by
  have h : (attainable k m cap).Nonempty := pay_exists m k (m+2) h0 le_rfl
  refine ⟨h,csSup_le h ?_⟩
  intro z hz
  have a := pay_bound h1 (show Pay m cap k (m+2) ((m:ℝ)+2) z from hz)
  rw [Nat.cast_add,Nat.cast_ofNat,sub_self,at_root] at a
  exact a

end
end Prophet58.Gate
