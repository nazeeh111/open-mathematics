import Prophet58.Feedback
import Mathlib.Topology.Order.Compact

/-! Lower envelopes of the two real rows of a deletion step.
The abscissa is the fraction of the take mass assigned to the first row. -/

namespace Prophet58.Tilt
noncomputable section
open MeasureTheory Set

structure Profile (m : ℕ) where
  f : ℝ → ℝ
  cont : Continuous f
  left : f 0 = 0
  right : f 1 = (m:ℝ)+1
  range : ∀ u ∈ Icc (0:ℝ) 1, f u ∈ Icc 0 ((m:ℝ)+1)

namespace Profile
variable {m : ℕ} (G : Profile m)

def respond (w : ℝ) := G.f (w/((m:ℝ)+2))

theorem respond_at (u : ℝ) : G.respond (((m:ℝ)+2)*u) = G.f u := by
  rw [respond,mul_div_cancel_left₀ _ (by positivity)]

def rowsAt (q x u : ℝ) := split (m+2:ℝ) q x (((m:ℝ)+2)*u) (G.f u)

def floorAt (q x : ℝ) := sInf (G.rowsAt q x '' Icc 0 1)

theorem joint (q : ℝ) : Continuous (Function.uncurry (G.rowsAt q)) := by
  have h := G.cont
  unfold Function.uncurry rowsAt split layer
  fun_prop

theorem floor_cont (q : ℝ) : Continuous (G.floorAt q) :=
  isCompact_Icc.continuous_sInf (f := G.rowsAt q) (G.joint q)

theorem floor_le (q x : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    G.floorAt q x ≤ G.rowsAt q x u := by
  have h : Continuous (G.rowsAt q x) := (G.joint q).comp (Continuous.prodMk_right x)
  exact csInf_le (isCompact_Icc.bddBelow_image h.continuousOn) (mem_image_of_mem _ hu)

theorem le_floor (q x a : ℝ) (h : ∀ u ∈ Icc (0:ℝ) 1, a ≤ G.rowsAt q x u) :
    a ≤ G.floorAt q x := by
  refine le_csInf ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

theorem floor_nonneg {q x : ℝ} (hq : 0 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ G.floorAt q x := by
  apply G.le_floor
  intro u hu
  have hy := sub_nonneg.mpr hx.2
  have hw := mul_nonneg (show 0 ≤ (m:ℝ)+2 by positivity) hu.1
  have hw' := mul_le_of_le_one_right (show 0 ≤ (m:ℝ)+2 by positivity) hu.2
  have hz := G.range u hu
  have aux (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) : 0 ≤ layer q s r :=
    le_min hs (mul_nonneg hq (add_nonneg hs hr))
  exact add_nonneg (aux _ _ (mul_nonneg hx.1 hw) (mul_nonneg hy hz.1))
    (aux _ _ (mul_nonneg hx.1 (sub_nonneg.mpr hw'))
      (mul_nonneg hy (by linarith only [hz.2])))

theorem floor_label (P : Label) (q : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    P.avg (G.floorAt q) ≤ G.rowsAt q P.rate u := by
  let row (w z x : ℝ) := layer q (x*w) ((1-x)*z)
  have hc (w z : ℝ) : Continuous (row w z) := by unfold row layer; fun_prop
  have h (w z : ℝ) : P.avg (row w z) ≤ row w z P.rate :=
    avg_layer P (hc w z) w z q (fun _ => le_rfl)
  let w := ((m:ℝ)+2)*u
  let z := G.f u
  let v := (m:ℝ)+2-w
  let a := (m:ℝ)+2-1-z
  have i := P.finite (hc w z)
  have j := P.finite (hc v a)
  have e : P.avg (G.floorAt q) ≤ P.avg (row w z) + P.avg (row v a) := by
    unfold Label.avg
    rw [← integral_add i j]
    exact integral_mono (P.finite (G.floor_cont q)) (i.add j) (fun x => G.floor_le q x hu)
  exact e.trans (add_le_add (h w z) (h v a))

theorem forced_label (P : Label) (q : ℝ) :
    P.avg (G.floorAt q) ≤ q*((m:ℝ)+2-(1-P.rate)) := by
  have u := G.floor_label P q (left_mem_Icc.mpr zero_le_one)
  simp only [rowsAt,split,G.left,mul_zero,sub_zero,layer,add_zero,min_self,zero_add] at u
  exact (u.trans (min_le_right _ _)).trans (le_of_eq (by ring))

theorem policy {p y : ℝ} (hy : y ≤ (m+2:ℝ)) :
    ∃ u ∈ Icc (0:ℝ) 1,
      y = req p (((m:ℝ)+2)*u) (G.f u) ∨
      (y ≤ 1-p ∧ ((m:ℝ)+2)*u = 0 ∧ G.f u = 0) := by
  rcases le_total (1-p) y with h | h
  · let a (u : ℝ) := req p (((m:ℝ)+2)*u) (G.f u)
    have ha : Continuous a := by
      have := G.cont
      unfold a req mix
      fun_prop
    have h₀ : a 0 = 1-p := by simp [a,req,mix,G.left]
    have h₁ : a 1 = (m:ℝ)+2 := by simp [a,req,mix,G.right]; ring
    have hy' : y ∈ Icc (a 0) (a 1) := by rw [h₀,h₁]; exact ⟨h,hy⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one ha.continuousOn hy'
    exact ⟨u,hu,Or.inl he.symm⟩
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,Or.inr ⟨h,mul_zero _,G.left⟩⟩

end Profile
end
end Prophet58.Tilt
