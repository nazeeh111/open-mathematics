import Prophet58.AffineMenu
import Prophet58.AffineProgram
import Prophet58.Assembly

/-! A single pair of displacements with no payment. The right
parameter q may be 1. This covers all cutoffs strictly below 1
when q=1, with no estimate of the support cut. -/
namespace Prophet58.Affine
noncomputable section
open Set

structure Row (L : ℕ) (D E : Samples) (a q : ℝ) : Prop where
  base : baseline D E
  hit : ∀ ⦃x c⦄, D.atMost x c → ∃ G : ℝ, 0 ≤ G ∧
    (G=1 ∨ guard L a x G) ∧ stencil D E x c ((1-a)*G) (q*G) 0

variable {D E : Samples} {a p q c : ℝ} {L m : ℕ}

theorem Row.permit (h : Row L D E a q) (ha : 0 < a) (hl : a ≤ p)
    (hp : p < 1) (hu : p ≤ q) : legal L D E p 0 := by
  intro x c hx hxp
  obtain ⟨G,hG,lim,f⟩ := h.hit hx
  have ok : guard L p x G := by
    rcases lim with rfl|test
    · exact at_one L hxp
    exact test.expand le_rfl le_rfl hl
  refine ⟨G,ok.2,?_⟩
  intro l t _
  have e := f.tested h.base hx le_rfl hG (hl.trans_lt hp)
    (ha.trans_le (hl.trans hu)) le_rfl le_rfl
  exact (one_knot h.base hx e (hl.trans_lt hp) (ha.trans_le hl)
    hp.le hl hu).holds l t

def last (x c : ℝ) (hc : 0 ≤ c) : Samples where
  atMost u v := u=x ∧ v=c
  nn h := hc.trans h.2.ge

theorem last_row (E : Samples) (a q : ℝ) (n : ℕ)
    (hc : 0 ≤ c) (h : E.atMost n c) : Row (n+1) (last (n+1:ℝ) c hc) E a q := by
  constructor
  · intro x v hx l
    rcases hx with ⟨rfl,rfl⟩
    rw [add_sub_cancel_right]
    exact l.valid h
  · intro x v hx
    rcases hx with ⟨rfl,rfl⟩
    refine ⟨0,le_rfl,Or.inr (at_top n a),?_⟩
    intro l t
    simp

theorem zero_fee {p : ℝ} {b : ℕ} {f : ℝ → ℝ} {M y : ℝ} {t : Tree}
    (v : Valid M p f b y t) : sumFee (fee (fun _ => 0)) t = 0 := by
  induction v with
  | full | forced => rfl
  | step _ _ _ _ _ _ _ _ _ l r => simp [sumFee,fee,mix,l,r]

theorem free_bound {A : ℕ → Samples} (hM : m+2 ≤ L)
    (ha : 0 < a) (ha' : a < 1) (h₀ : a ≤ q) (hp : p ≤ q) (h₁ : p < 1)
    (start : ∀ ⦃x c⦄, (A 0).atMost x c → x ≤ c)
    (steps : ∀ i, i < L → Row L (A (i+1)) (A i) a q)
    (root : (A L).atMost L c)
    {t : Tree} (v : Valid (m+2) p (feedback m) (m+2) (m+2) t) :
    cost (m+2) t ≤ c := by
  let cap := max a p
  have upper : cap < 1 := max_lt ha' h₁
  have cert : Program L A a cap (fun _ => 0) := by
    refine ⟨ha,le_max_left _ _,upper,rfl,fun _ _ _ => le_rfl,start,
      fun i hi => (steps i hi).base,?_⟩
    intro b hb u hl hu
    exact (steps b hb).permit ha hl (hu.trans_lt upper) (hu.trans (max_le h₀ hp))
  have env := tighten (cert.envelope hM) (show p ≤ cap from le_max_right _ _)
  have g := cost_le env v (by push_cast;exact le_rfl)
  have u := cert.increase hM le_rfl
  push_cast at u
  rw [zero_fee v,add_zero] at g
  exact g.trans (u.trans (sample root))

end
end Prophet58.Affine
