import Prophet58.Knots

/-!
The continuation times in this module are integers. At b rejections left
the input function is a spatial slice at time b/M in the paper.
The local interpolation argument and the step in the cost recursion hold
for arbitrary convex slices. Analytic and finite-enclosure hypotheses are
kept separate from this implication.
-/

namespace Prophet58
noncomputable section

def Q (W : ℝ → ℝ) (x h p g : ℝ) : ℝ :=
  (mix p (W (x-h*g)) (W x) - W (x-p*(h*g))) / (p*(1-p)*h^2)

variable {W : ℝ → ℝ} {p q h : ℝ}

theorem Q_scale (W : ℝ → ℝ) (x g : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hh : 0 < h) :
    (p*Q W x h p g)*((1-p)*h^2) =
    mix p (W (x-h*g)) (W x) - W (x-p*(h*g)) := by
  have hp1 := sub_pos.mpr hp'
  unfold Q
  field_simp
  ring

theorem Q_nonneg (hw : ConvexOn ℝ Set.univ W) (x h g : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ Q W x h p g := by
  have v := interpolate hw hp hp' (x-h*g) x
  rw [show mix p (x-h*g) x = x-p*(h*g) by unfold mix; ring] at v
  exact div_nonneg (sub_nonneg.mpr v)
    (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sq_nonneg h))

theorem alpha_Q (hw : ConvexOn ℝ Set.univ W) (x g : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) (hh : 0 < h) :
    p*Q W x h p g ≤ q*Q W x h q g := by
  have hp' := lt_of_le_of_lt hpq hq
  have c := chord hw (x-h*g) (h*g) (sub_nonneg.mpr hq.le)
     (sub_pos.mpr hp') (sub_le_sub_left hpq 1)
  rw [show x-h*g+(1-q)*(h*g) = x-q*(h*g) by ring,
      show x-h*g+(1-p)*(h*g) = x-p*(h*g) by ring] at c
  have l := congrArg (fun v => v*(1-q)) (Q_scale W x g hp hp' hh)
  have r := congrArg (fun v => v*(1-p)) (Q_scale W x g (hp.trans_le hpq) hq hh)
  have d := mul_pos (mul_pos (sub_pos.mpr hp') (sub_pos.mpr hq)) (sq_pos_of_pos hh)
  apply le_of_mul_le_mul_right _ d
  dsimp only [mix] at l r
  linarith only [l,r,c]

/-- The three-point divided difference on nondegenerate offsets. -/
def dd (U : ℝ → ℝ) (x u v : ℝ) :=
  ((u-v)*U x+v*U (x-u)-u*U (x-v))/(u*v*(u-v))

theorem triangular (W : ℝ → ℝ) (x : ℝ) {g : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hg : 0 < g) :
    Q W x h p g = g^2*dd W x (h*g) (p*(h*g)) := by
  have hp1 := sub_pos.mpr hp'
  have hj := mul_pos hh hg
  have hu := sub_pos.mpr (mul_lt_of_lt_one_left hj hp')
  unfold Q dd mix
  field_simp
  ring

/-- The two coordinate identities for a virtual decision. -/
def position (b : ℕ) (y h : ℝ) := (y-b)*h

theorem coords (b : ℕ) (p w z h : ℝ) :
    position (b+1) w h = position b z h - h*(1+z-w) ∧
    position (b+1) (req p w z) h = position b z h - p*(h*(1+z-w)) := by
  unfold position req mix
  push_cast
  exact ⟨by ring,by ring⟩

theorem Q_payment {V F : ℝ → ℝ} {a t b : ℝ}
    (hw : ConvexOn ℝ Set.univ W)
    (x g : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (hh : 0 < h) (ht : t = a*h^2)
    (price : q*Q W x h q g ≤ a*(F (Q W x h q g)+b))
    (slope : t*F (Q W x h q g) ≤ W x - V x) :
    mix p (W (x-h*g)) (V x) ≤ W (x-p*(h*g)) + (1-p)*t*b := by
  have hp' := lt_of_le_of_lt hpq hq
  have h0 := alpha_Q hw x g hp hpq hq hh
  have h1 := mul_le_mul_of_nonneg_right (h0.trans price) (sq_nonneg h)
  have h2 : p * Q W x h p g * h^2 ≤ W x - V x + t*b := by
    rw [ht] at slope ⊢
    linarith only [h1,slope]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp'.le)
  have h4 := Q_scale W x g hp hp' hh
  unfold mix at h4 ⊢
  linarith only [h3,h4]

def scaled (D h : ℝ) (U : ℕ → ℝ → ℝ) (b : ℕ) (y : ℝ) :=
  D * U b (position b y h)

def payment (D t : ℝ) (B : ℝ → ℝ) (p : ℝ) := D*((1-p)*t*B p)

/-- Turn bounds at one common spatial argument x and two choices of time
into an envelope valid on the original binary tree. -/
theorem time_envelope {M cap a D t : ℝ} {f F B cut : ℝ → ℝ} {U : ℕ → ℝ → ℝ}
    (hD : 0 < D) (hh : 0 < h) (scale : D*h=1)
    (ht : t = a*h^2) (ht' : 0 ≤ t)
    (hW : ∀ b, ConvexOn ℝ Set.univ (U b))
    (h0 : ∀ b x, 0 ≤ U b x) (h1 : ∀ x, x ≤ U 0 x)
    (hcap : cap < 1)
    (hB : ∀ p, 0 < p → p ≤ cap → 0 ≤ B p)
    (hcut : ∀ p, 0 < p → p ≤ cap → p ≤ cut p ∧ cut p < 1)
    (controls : ∀ (b : ℕ) p w, (b+1:ℝ) ≤ M → 0 < p → p ≤ cap → 0 ≤ w → w ≤ M →
       0 ≤ f w → f w ≤ M-1 → req p w (f w) ≤ M →
       let x := position b (f w) h
       let z := Q (U (b+1)) x h (cut p) (1+f w-w)
       cut p * z ≤ a*(F z + B p) ∧ t*F z ≤ U (b+1) x - U b x) :
    Envelope M cap f (payment D t B) (scaled D h U) where
  nonnegative := fun b y _ _ => mul_nonneg hD.le (h0 b (position b y h))
  terminal := by
    intro y _ _
    have h2 := mul_le_mul_of_nonneg_left (h1 (position 0 y h)) hD.le
    apply le_trans _ h2
    simp only [position, Nat.cast_zero, sub_zero]
    exact le_of_eq (by rw [mul_left_comm D y, scale, mul_one])
  fee := fun p h1 h2 =>
    mul_nonneg hD.le (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (h2.trans hcap.le)) ht') (hB p h1 h2))
  step := by
    intro b p w hb hp hc _ hw hw' hz hz' hr
    have co := controls b p w hb hp hc hw hw' hz hz' hr
    have cc := hcut p hp hc
    have he := Q_payment (V := U b) (F := F) (hW (b+1)) (position b (f w) h)
      (1+f w-w) hp cc.1 cc.2 hh ht co.1 co.2
    have he' := mul_le_mul_of_nonneg_left he hD.le
    obtain ⟨hleft,hpre⟩ := coords b p w (f w) h
    unfold scaled payment
    rw [hleft,hpre]
    unfold mix at he' ⊢
    linarith only [he']

theorem Q_grow (hw : ConvexOn ℝ Set.univ W) (x : ℝ)
    {g G : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hh : 0 ≤ h)
    (hg : 0 ≤ g) (hG : g ≤ G) : Q W x h p g ≤ Q W x h p G := by
  unfold Q
  apply div_le_div_of_nonneg_right _ (mul_nonneg
    (mul_nonneg hp (sub_nonneg.mpr hp'.le)) (sq_nonneg h))
  generalize hu : h*g = u
  generalize hv : h*G = v
  have hu0 : 0 ≤ u := hu ▸ mul_nonneg hh hg
  have huv : u ≤ v := by rw [← hu,← hv]; exact mul_le_mul_of_nonneg_left hG hh
  rcases (hu0.trans huv).eq_or_lt with eq | pos
  · have : u=v := by linarith only [eq,hu0,huv]
    rw [this]
  have hpu := mul_le_mul_of_nonneg_left huv hp
  have hv' := mul_lt_of_lt_one_left pos hp'
  have dist : 0 < v-p*u := by linarith only [hpu,hv']
  have a := chord hw (x-v) 1 (sub_nonneg.mpr huv) dist
    (show v-u ≤ v-p*u by linarith only [mul_le_of_le_one_left hu0 hp'.le])
  have b := chord hw (x-v) 1 (sub_nonneg.mpr hv'.le) dist
    (show v-p*v ≤ v-p*u by linarith only [hpu])
  rw [show x-v+(v-u)*1 = x-u by ring,
      show x-v+(v-p*u)*1 = x-p*u by ring] at a
  rw [show x-v+(v-p*v)*1 = x-p*v by ring,
      show x-v+(v-p*u)*1 = x-p*u by ring] at b
  have c := mul_le_mul_of_nonneg_left a hp
  apply le_of_mul_le_mul_left _ dist
  unfold mix
  linarith only [b,c]


end
end Prophet58
