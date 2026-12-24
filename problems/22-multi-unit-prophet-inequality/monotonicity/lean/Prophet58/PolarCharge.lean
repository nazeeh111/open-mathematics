import Prophet58.PolarOrder

/-! The price includes the factor one minus the action. Only
nonnegativity and the zero price of the zero action are used here.
Stopping voluntarily also at a boundary cannot improve its optimum. -/

namespace Prophet58.Polar
noncomputable section

structure Charge (cap : ℝ) where
  price : ℝ → ℝ
  free : price 0 = 0
  nonneg : ∀ p, 0 ≤ p → p ≤ cap → 0 ≤ price p

namespace Charge
variable {cap : ℝ} {m j b : ℕ} {y z x : ℝ} {t : Tree}

def ofRate (pc : cap ≤ 1) (B : ℝ → ℝ)
    (hz : B 0 = 0) (hn : ∀ p, 0 ≤ p → p ≤ cap → 0 ≤ B p) : Charge cap :=
  ⟨fun p => (1-p)*B p,by simp [hz],fun p hp hc =>
    mul_nonneg (sub_nonneg.mpr (hc.trans pc)) (hn p hp hc)⟩

/-- A clipped decision is dominated by voluntary stopping.
The other decisions include the price at the current visit. -/
inductive Net (G : Charge cap) (m : ℕ) : ℕ → ℕ → ℝ → ℝ → Prop where
  | stop (j b : ℕ) (y : ℝ) : Net G m j b y 0
  | last (j : ℕ) (y : ℝ) : Net G m (j+1) 0 y y
  | step {j b : ℕ} {p w l r : ℝ}
      (hp : 0 ≤ p) (hc : p ≤ cap) (hw : 0 ≤ w) (hu : w ≤ (m:ℝ)+2)
      (sel : Net G m j (b+1) w l) (rej : Net G m (j+1) b (feedback m w) r) :
      Net G m (j+1) (b+1) (req p w (feedback m w)) (mix p l r-G.price p)

variable {G : Charge cap}

theorem Net.upper (pc : cap ≤ 1) (h : G.Net m j b y z) (hy : 0 ≤ y) :
    z ≤ y := by
  induction h with
  | stop => exact hy
  | last => exact le_rfl
  | @step j b p w l r hp hc hw hu _ _ ih ir =>
    have hq := hc.trans pc
    exact (sub_le_self _ (G.nonneg _ hp hc)).trans
      ((mix_mono hp hq (ih hw) (ir (pass m hw hu).1)).trans
        (le_add_of_nonneg_right (sub_nonneg.mpr hq)))

theorem Net.expand (h : G.Net m j b y z) : G.Net m (j+1) b y z := by
  induction h with
  | stop => exact .stop _ _ _
  | last => exact .last _ _
  | step hp hc hw hu _ _ ih ir => exact .step hp hc hw hu ih ir

theorem Net.shifted (hc : 0 ≤ cap) (hu : y ≤ (m:ℝ)+2) (hy : 1 ≤ y)
    (h : G.Net m (j+1) b (y-1) x) : G.Net m (j+1) (b+1) y x := by
  obtain ⟨w,hw,huw,e⟩ := incoming_mass m (p := 0) (by simpa only [sub_zero] using hy) hu
  have a : y-1 = feedback m w := by rw [e]; unfold req mix; ring
  rw [a] at h
  have r := Net.step le_rfl hc hw huw (.stop _ _ _) h
  rw [← e,G.free,show mix 0 0 x = x by unfold mix; ring,sub_zero] at r
  exact r

def optimum (G : Charge cap) (m j b : ℕ) (y : ℝ) :=
  sSup {z | G.Net m j b y z}

theorem Net.le_optimum (pc : cap ≤ 1) (h : G.Net m j b y z) (hy : 0 ≤ y) :
    z ≤ G.optimum m j b y :=
  le_csSup (s := {r | G.Net m j b y r}) ⟨y,fun _ hr => Net.upper pc hr hy⟩ h

theorem tree_net (G : Charge cap) (fit : Fits j b t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) b y t) :
    ∃ z, G.Net m j b y z ∧ cost y t ≤ z + sumFee G.price t := by
  induction fit generalizing y with
  | full b => exact ⟨0,.stop _ _ _,by simp [cost,sumFee]⟩
  | forced k c => exact ⟨y,.last _ _,by simp [cost,sumFee]⟩
  | @step k b s r p w z hs hr ih it =>
    cases valid with
    | step hy hy' hp hc hp1 hz rule left right =>
      rcases rule with e|a
      · obtain ⟨l,hl,u⟩ := ih left
        obtain ⟨v,hv,d⟩ := it right
        have g := mix_mono hp.le hp1.le u d
        rw [mix_add] at g
        rw [e]
        refine ⟨_,.step hp.le hc left.range.1 left.range.2 hl hv,?_⟩
        simp only [cost,sumFee]
        linarith only [g]
      · have nn := sum_nonneg (Valid.step hy hy' hp hc hp1 hz (Or.inr a) left right)
          (fun q h h' => G.nonneg q h.le h')
        refine ⟨0,.stop _ _ _,?_⟩
        rw [cost,zero_cost left a.2.1,zero_cost right a.2.2,
          show mix p 0 0 = 0 by simp [mix],zero_add]
        exact nn

theorem tree_le (G : Charge cap) (pc : cap ≤ 1) (fit : Fits j b t)
    (valid : Valid ((m:ℝ)+2) cap (feedback m) b y t) :
    cost y t ≤ G.optimum m j b y + sumFee G.price t := by
  obtain ⟨z,hz,h⟩ := G.tree_net fit valid
  exact h.trans (add_le_add (hz.le_optimum pc valid.range.1) le_rfl)

end Charge
end
end Prophet58.Polar
