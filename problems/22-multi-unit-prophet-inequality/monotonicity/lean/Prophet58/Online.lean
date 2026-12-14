import Prophet58.IID

/-!
A deterministic online policy chooses a measurable set for the next
offer and can use any admissible continuation conditional on that
offer. The payoff must be jointly measurable. Independent random
seeds are handled by conditioning on the seed.
-/

namespace Prophet58.IID
noncomputable section
open Set MeasureTheory Function

def Online : (n k : ℕ) → (Word n → ℝ) → Prop
  | 0, _, g => g = fun _ => 0
  | _+1, 0, g => g = fun _ => 0
  | n+1, k+1, g => Measurable g ∧ ∃ s : Set ℝ, MeasurableSet s ∧
      (∀ x ∈ s, Online n k (fun w => g (join x w) - x)) ∧
      (∀ x ∉ s, Online n (k+1) (fun w => g (join x w)))

variable {n k : ℕ} {g : Word n → ℝ} (L : Law)

theorem Online.mble (p : Online n k g) : Measurable g := by
  cases n with
  | zero => rw [Online] at p; rw [p]; exact measurable_const
  | succ n =>
    cases k with
    | zero => rw [Online] at p; rw [p]; exact measurable_const
    | succ k => rw [Online] at p; exact p.1

theorem Online.feasible (p : Online n k g) (w : Word n) : Feasible w k (g w) := by
  induction n generalizing k with
  | zero =>
    rw [Online] at p
    rw [p]
    exact .empty _ _
  | succ n ih =>
    cases k with
    | zero =>
      rw [Online] at p
      rw [p]
      exact .stop _
    | succ k =>
      rw [Online] at p
      obtain ⟨_,s,_,ha,hr⟩ := p
      by_cases h : first w ∈ s
      · have e := ih (ha _ h) (rest w)
        rw [split] at e
        have u := Feasible.take (w := w) e
        rwa [add_sub_cancel] at u
      · have e := ih (hr _ h) (rest w)
        rw [split] at e
        exact .pass e

theorem Online.integrable (p : Online n k g) : Integrable g (draws L n) :=
  bounded_int L p.mble p.feasible

theorem Online.best (p : Online n k g) :
    (∫ w, g w ∂draws L n) ≤ online L n k := by
  induction n generalizing k with
  | zero =>
    rw [Online] at p
    rw [p,integral_zero]
    exact le_rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [Online] at p
      rw [p,integral_zero]
      exact le_rfl
    | succ k =>
      have hp := p.integrable L
      have hint := ((MeasurePreserving.symm (view n) (preserves L n)).integrable_comp hp.aestronglyMeasurable).mpr hp
      rw [disintegrate L hp,online]
      refine integral_mono hint.integral_prod_left
        ((L.finite.add (integrable_const _)).sup (integrable_const _)) ?_
      rw [Online] at p
      obtain ⟨_,s,_,ha,hr⟩ := p
      intro x
      by_cases hx : x ∈ s
      · refine le_trans ?_ (le_max_left _ _)
        have i := (ha _ hx).integrable L
        have v := ih (ha x hx)
        have he : (fun w : Word n => g (join x w)) =
            (fun w => x+(g (join x w)-x)) := by
          funext w
          ring
        change (∫ w, g (join x w) ∂draws L n) ≤ _
        rw [he,integral_add (integrable_const _) i,integral_const,
          measureReal_univ_eq_one,one_smul]
        exact add_le_add le_rfl v
      · exact (ih (hr x hx)).trans (le_max_right _ _)

def rewards (n k : ℕ) : Set ℝ :=
  {v | ∃ g, Online n k g ∧ (∫ w, g w ∂draws L n) = v}

theorem realized (n k : ℕ) : online L n k ∈ rewards L n k := by
  induction n generalizing k with
  | zero =>
    exact ⟨_,show Online 0 k (fun _ => 0) from rfl,integral_zero _ _⟩
  | succ n ih =>
    cases k with
    | zero =>
      exact ⟨_,show Online (n+1) 0 (fun _ => 0) from rfl,integral_zero _ _⟩
    | succ k =>
      obtain ⟨a,ha,ea⟩ := ih k
      obtain ⟨b,hb,eb⟩ := ih (k+1)
      let s := {x : ℝ | online L n (k+1) ≤ x+online L n k}
      have hs : MeasurableSet s :=
        measurableSet_le measurable_const (measurable_id.add measurable_const)
      let g := fun w : Word (n+1) =>
        if first w ∈ s then first w + a (rest w) else b (rest w)
      have p : Online (n+1) (k+1) g := by
        rw [Online]
        refine ⟨Measurable.ite ((first_meas n) hs)
          ((first_meas n).add (ha.mble.comp (rest_meas n))) (hb.mble.comp (rest_meas n)),
            s,hs,?_,?_⟩
        · intro x hx
          simpa [g,hx] using ha
        · intro x hx
          simpa [g,hx] using hb
      refine ⟨g,p,?_⟩
      rw [disintegrate L (p.integrable L),online]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases h : x ∈ s
      · simp only [g,head_join,rest_join,if_pos h]
        rw [integral_add (integrable_const _) (ha.integrable L),integral_const,
          measureReal_univ_eq_one,one_smul,ea,max_eq_left h]
      · simp only [g,head_join,rest_join,if_neg h]
        rw [eb,max_eq_right (le_of_not_ge h)]

theorem optimal (n k : ℕ) : IsGreatest (rewards L n k) (online L n k) := by
  refine ⟨realized L n k,?_⟩
  rintro _ ⟨g,h,rfl⟩
  exact h.best L

theorem randomized_bound {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {G : Ω × Word n → ℝ} (hm : Measurable G)
    (hp : ∀ᵐ u ∂ν, Online n k (fun w => G (u,w))) :
    (∫ z, G z ∂ν.prod (draws L n)) ≤ online L n k := by
  have h : Integrable G (ν.prod (draws L n)) := by
    have h1 := (integrable_const (μ := ν) (1:ℝ)).mul_prod (bound_int L n)
    refine h1.mono' hm.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm (show Measurable
      (fun x : Ω × Word n => (1:ℝ) * bound n x.2) from ?_))).mpr
    · filter_upwards [hp] with u hu
      exact Filter.Eventually.of_forall fun w => by
        simpa only [Real.norm_eq_abs,one_mul] using (hu.feasible w).bounded
    · have h2 (i : ℕ) : Measurable (bound i) := by
        induction i with
        | zero => exact measurable_const
        | succ i ih => exact (continuous_abs.measurable.comp (first_meas i)).add (ih.comp (rest_meas i))
      exact measurable_const.mul ((h2 n).comp measurable_snd)
  rw [integral_prod _ h]
  have b := integral_mono_ae h.integral_prod_left (integrable_const (online L n k))
    (hp.mono (fun x hx => hx.best L))
  simpa using b

end
end Prophet58.IID
