import Prophet58.PolarBid

/-! The charged optimum as a supremum of affine functions.
The slope bounds imply monotonicity and the sharp Lipschitz bound. -/
namespace Prophet58.Polar.Charge
noncomputable section
open Set

variable {m j b : ℕ} {cap u v x y z C : ℝ} {G : Charge cap}

theorem Bid.bound (hc : 0 ≤ cap) (pc : cap ≤ 1) (h : G.Bid m j b x C)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    x*y-C ≤ G.optimum m j b y := by
  obtain ⟨v,hv,e⟩ := (h.minorant hc pc).below _ hy hu
  exact e.trans (hv.le_optimum pc hy)

/-- An upper test that eliminates the incoming mass in all descendants. -/
theorem optimum_le (pc : cap ≤ 1) (G : Charge cap)
    (h : ∀ x C, G.Bid m j b x C → x*y-C ≤ z) :
    G.optimum m j b y ≤ z := by
  apply csSup_le (show {v | G.Net m j b y v}.Nonempty from ⟨0,.stop _ _ _⟩)
  intro v hv
  obtain ⟨x,C,hh,e⟩ := Net.represented pc hv
  exact e.trans (h x C hh)

def lines (G : Charge cap) (m j b : ℕ) (y : ℝ) :=
  {z | ∃ x C, G.Bid m j b x C ∧ z = x*y-C}

theorem dual (G : Charge cap) (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (hy : 0 ≤ y) (hu : y ≤ (m:ℝ)+2) :
    G.optimum m j b y = sSup (G.lines m j b y) := by
  have ub : ∀ z ∈ G.lines m j b y, z ≤ G.optimum m j b y := by
    rintro _ ⟨x,C,h,rfl⟩
    exact h.bound hc pc hy hu
  have bounded : BddAbove (G.lines m j b y) := ⟨_,ub⟩
  apply le_antisymm
  · exact G.optimum_le pc (fun _ _ h => le_csSup bounded ⟨_,_,h,rfl⟩)
  · have h : (G.lines m j b y).Nonempty := ⟨_,0,0,.zero _ _,rfl⟩
    exact csSup_le h ub

theorem interval (G : Charge cap) (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ (m:ℝ)+2) :
    G.optimum m j b x ≤ G.optimum m j b y ∧
    G.optimum m j b y - G.optimum m j b x ≤ y-x := by
  constructor
  · apply G.optimum_le pc
    intro s D hs
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left h (hs.minorant hc pc).left) D).trans
      (hs.bound hc pc (hx.trans h) hy)
  · rw [sub_le_iff_le_add]
    apply G.optimum_le pc
    intro s D hs
    have r := mul_le_of_le_one_left (sub_nonneg.mpr h) (hs.minorant hc pc).right
    linarith only [r,hs.bound hc pc hx (h.trans hy)]

theorem convex (G : Charge cap) (m j b : ℕ) (hc : 0 ≤ cap) (pc : cap ≤ 1)
    (hx : x ∈ Icc 0 ((m:ℝ)+2)) (hy : y ∈ Icc 0 ((m:ℝ)+2))
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    G.optimum m j b (mix p x y) ≤ mix p (G.optimum m j b x) (G.optimum m j b y) := by
  apply G.optimum_le pc
  intro s D hs
  refine le_trans ?_ (mix_mono hp hq (hs.bound hc pc hx.1 hx.2) (hs.bound hc pc hy.1 hy.2))
  unfold mix
  exact le_of_eq (by ring)

end
end Prophet58.Polar.Charge
