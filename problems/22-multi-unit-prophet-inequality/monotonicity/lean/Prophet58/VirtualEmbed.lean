import Prophet58.Calibrated
import Prophet58.VirtualTest

/-! Collapsing each conditional law to its mean gives a finite virtual
rule with the exact deficit. No conditional information is used after
exhaustion, so the same base rate can be used at all such positions. -/
namespace Prophet58.Virtual
noncomputable section
open Real Set

variable {k m b : ℕ} {a : ℝ} {t : Tree} {A : Functional}

theorem extend_plan (h : Allocated m t A) (hf : Fits k b t)
    (ha : a ∈ Icc (0:ℝ) 1) :
    ∃ R S, Plan (k+b) k R S ∧ (∀ f, S f = unused t * f a) ∧
      ∀ f, Test f → R f ≤ A f := by
  induction h generalizing k b with
  | full l =>
    cases hf with
    | full i =>
      rw [zero_add]
      exact ⟨0,point _ a,Plan.past _ a ha,fun _ => rfl,fun _ _ => le_rfl⟩
  | forced j P hj =>
    cases hf with
    | forced i =>
      rw [Nat.add_zero]
      refine ⟨point (i+1) P.rate,0,Plan.uniform _ _ (rate_range P) le_rfl,?_,?_⟩
      · intro f; simp [unused]
      · intro f v
        rw [point,Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left (v.label P) (by positivity)
  | step P d hd hu hs hr hl ht =>
    cases hf with
    | @step i j _ _ _ _ _ s u =>
      obtain ⟨R,S,e,x,l⟩ := hl s
      obtain ⟨T,U,f,y,r⟩ := ht u
      rw [show i+1+(j+1)=i+(j+1)+1 by omega]
      rw [show i+1+j=i+(j+1) by omega] at f
      refine ⟨node P.rate R T,blend P.rate S U,Plan.step _ (rate_range P) e f,?_,?_⟩
      · intro g
        simp only [blend,x,y,unused,mix]
        ring
      · intro g z
        exact add_le_add (z.label P) (mix_mono (rate_range P).1 (rate_range P).2
          (l g z) (r g z))

theorem Plan.past_nonneg {R S : Functional} {j n : ℕ} (p : Plan n j R S) :
    0 ≤ S (fun x => x) :=
  p.mass.2.nonneg _ (fun _ hx => hx.1)

def records (k m : ℕ) : Set ℝ :=
  {d | ∃ R S, Plan (k+m+3) (k+1) R S ∧ Below k m (R+S) ∧ S (fun x => x) = d}

theorem cost_record (k m : ℕ) :
    ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) ∈ records k m := by
  obtain ⟨C⟩ := calibration k m
  let a := rate k m
  let N := (k:ℝ)+m+3
  have a₁ : a ∈ Icc (0:ℝ) 1 := ⟨(rate_bounds k m).1.le,(rate_bounds k m).2.le⟩
  have a₂ : N*a=k+1 := by
    unfold a rate N
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨R,S,f,x,z⟩ := extend_plan C.allocated C.fit a₁
  rw [show k+1+(m+2)=k+m+3 by omega] at f
  have w := (exact_masses C.allocated C.fit C.pool).2
  refine ⟨R,S,f,?_,?_⟩
  · intro g v
    have e := (z g v).trans_eq (C.pool g v.cont)
    have hn : 0 ≤ unused C.t := by
      have q := f.mass.2.nonneg (fun _ => 1) (by intros;exact zero_le_one)
      rwa [x,mul_one] at q
    have a₃ : 0 ≤ 1-val (k+1) (k+m+3) :=
      nonneg_of_mul_nonneg_right (hn.trans_eq w) (by positivity)
    have b := mul_le_mul_of_nonneg_left (v.pool k m a₂ a₁) a₃
    rw [Pi.add_apply,x,w]
    linarith only [e,b]
  · rw [x,w, mul_right_comm]
    exact congrArg (fun t => t*(1-val (k+1) (k+m+3))) a₂

def minimum (k m : ℕ) := sInf (records k m)

theorem lower (k m : ℕ) :
    minimum k m ≤ ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) := by
  apply csInf_le _ (cost_record k m)
  refine ⟨0,?_⟩
  rintro d ⟨R,S,g,_,rfl⟩
  exact g.past_nonneg

end
end Prophet58.Virtual
