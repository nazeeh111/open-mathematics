import Prophet58.GateComplete

/-! The attainable expectations are monotone in the selection
budget in the sense of majorization of each individual witness. -/

namespace Prophet58.Polar
noncomputable section
open Set Gate

variable {m j b : ℕ} {t p cap u v x y w A B C : ℝ}

theorem pass (m : ℕ) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2) :
    0 ≤ feedback m w ∧ feedback m w ≤ (m:ℝ)+2 := by
  obtain ⟨d,hd,e,h⟩ := Pair.chart m hw hu
  have a := pass_range m hd
  rw [h]
  exact ⟨a.1,a.2.trans (sub_le_self _ zero_le_one)⟩

theorem nonneg (pc : cap ≤ 1) (h : Pay m cap j b y x) (hy : 0 ≤ y) : 0 ≤ x := by
  induction h with
  | empty => exact le_rfl
  | endtime => exact hy
  | clip => exact le_rfl
  | @node j b p w l r hp hc hw hu _ _ ih ir =>
    exact add_nonneg (mul_nonneg hp (ih hw))
      (mul_nonneg (sub_nonneg.mpr (hc.trans pc)) (ir (pass m hw hu).1))

theorem more (hc : 0 ≤ cap) (pc : cap ≤ 1) (h : Pay m cap j b y x)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    ∃ v, Pay m cap (j+1) b y v ∧ x ≤ v := by
  induction h with
  | empty b y =>
    obtain ⟨v,hv⟩ := pay_exists m 1 b hc hu
    exact ⟨v,hv,nonneg pc hv hy⟩
  | endtime => exact ⟨_,.endtime _ _,le_rfl⟩
  | clip _ _ hp hpc hi => exact ⟨0,.clip _ _ hp hpc hi,le_rfl⟩
  | @node j b p w l r hp hpc hw hw' _ _ ih ir =>
    obtain ⟨l',hl,al⟩ := ih hw hw'
    obtain ⟨z,u⟩ := pass m hw hw'
    obtain ⟨r',hr,ar⟩ := ir z u
    exact ⟨_,.node hp hpc hw hw' hl hr,mix_mono hp (hpc.trans pc) al ar⟩

theorem incoming_mass (m : ℕ) (hy : 1-p ≤ y) (hu : y ≤ (m:ℝ)+2) :
    ∃ w, 0 ≤ w ∧ w ≤ (m:ℝ)+2 ∧ y = req p w (feedback m w) := by
  obtain ⟨d,hd,e⟩ := solve_incoming m hy hu
  have hw := take_range m hd
  refine ⟨_,hw.1,hw.2,?_⟩
  rw [feedback_at m hd.1]
  exact e.symm

theorem shift (hc : 0 ≤ cap) (hu : y ≤ (m:ℝ)+2) (hy : 1 ≤ y)
    (h : Pay m cap (j+1) b (y-1) x) : Pay m cap (j+1) (b+1) y x := by
  obtain ⟨w,hw,hu',e⟩ := incoming_mass m (p := 0) (by simpa only [sub_zero] using hy) hu
  have a : y-1 = feedback m w := by rw [e]; unfold req mix; ring
  obtain ⟨l,hl⟩ := pay_exists m j (b+1) hc hu'
  rw [a] at h
  have h' := Pay.node le_rfl hc hw hu' hl h
  rw [← e,show mix 0 l x = x by unfold mix; ring] at h'
  exact h'

/-- The line is valid at every incoming mass, with a possibly
different attainable continuation for each mass. -/
structure Below (m : ℕ) (cap : ℝ) (j b : ℕ) (x C : ℝ) : Prop where
  left : 0 ≤ x
  right : x ≤ 1
  base : 0 ≤ C
  bound : ∀ y, 0 ≤ y → y ≤ (m:ℝ)+2 → ∃ v, Pay m cap j b y v ∧ x*y-C ≤ v

namespace Below

theorem zero (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1) :
    Below m cap j b 0 0 := by
  refine ⟨le_rfl,zero_le_one,le_rfl,?_⟩
  intro y hy hu
  obtain ⟨v,hv⟩ := pay_exists m j b hc hu
  exact ⟨v,hv,by simpa using nonneg pc hv hy⟩

theorem last (m j : ℕ) (cap : ℝ) : Below m cap (j+1) 0 1 0 := by
  refine ⟨zero_le_one,le_rfl,le_rfl,?_⟩
  intro y _ _
  exact ⟨y,.endtime j y,by simp⟩

theorem inherit_left (hc : 0 ≤ cap) (pc : cap ≤ 1) (h : Below m cap j b x C) :
    Below m cap (j+1) b x C := by
  refine ⟨h.left,h.right,h.base,?_⟩
  intro y hy hu
  obtain ⟨v,hv,a⟩ := h.bound y hy hu
  obtain ⟨z,hz,hb⟩ := more hc pc hv hy hu
  exact ⟨z,hz,a.trans hb⟩

theorem inherit_right (hc : 0 ≤ cap) (h : Below m cap (j+1) b x C) :
    Below m cap (j+1) (b+1) x (C+x) := by
  refine ⟨h.left,h.right,add_nonneg h.base h.left,?_⟩
  intro y _ hu
  rcases lt_or_ge y 1 with hy | hy
  · refine ⟨0,.clip j b le_rfl hc (by simpa using hy),?_⟩
    linarith only [h.base,mul_le_of_le_one_right h.left hy.le]
  obtain ⟨v,hv,a⟩ := h.bound (y-1) (sub_nonneg.mpr hy) (by linarith only [hu])
  exact ⟨v,shift hc hu hy hv,by linarith only [a]⟩

end Below
end
end Prophet58.Polar
