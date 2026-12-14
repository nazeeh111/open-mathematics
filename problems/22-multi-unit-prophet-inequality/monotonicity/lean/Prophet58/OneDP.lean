import Prophet58.OneChange
import Prophet58.OneStep

/-!
The weighted induction compares one-slot Bellman values for any
continuous profile with a nonnegative minimum and larger final value.
-/

namespace Prophet58.One
noncomputable section
open Threshold Real

variable {m : ℕ} {f : ℝ → ℝ} {p : ℝ}

theorem step_max (hf : Continuous f) (i : ℕ) :
    ∃ p ∈ unit, dp f (i+1) 1 = f p + (1-p)*dp f i 1 := by
  obtain ⟨p,hp,e,_⟩ := attains hf (dp f i 0) (dp f i 1)
  change next f (dp f i 0) (dp f i 1) = reward f (dp f i 0) (dp f i 1) p at e
  refine ⟨p,hp,?_⟩
  rw [dp,e,reward,mix,slot_zero,mul_zero,zero_add]

theorem option_le (hf : Continuous f) (hp : p ∈ unit) (m i : ℕ) :
    f (move m p) + survive m p*dp f i 1 ≤ dp f (i+1) 1 := by
  have h := lower hf i 0 (move_mem m hp)
  simpa only [mix,slot_zero,mul_zero,zero_add,move,sub_sub_cancel] using h

theorem change_relation (m : ℕ) (hp : p ∈ unit) :
    relation (m+2:ℝ) (1-p) (survive m p) := by
  rcases hp.2.eq_or_lt with h|h
  · exact Or.inl (sub_eq_zero.mpr h.symm)
  · exact Or.inr ⟨sub_pos.mpr h,survival m h⟩

theorem initial (hf : Continuous f) (hm : ∀ x ∈ unit, f x ≤ f 1) :
    dp f 1 1 = f 1 := by
  have v := enough hf (a := 1) ⟨zero_le_one,le_rfl⟩ hm 1 1 le_rfl
  simpa only [Nat.cast_one,one_mul] using v

theorem weighted (m : ℕ) (hf : Continuous f)
    (hbox : ∀ p ∈ unit, 0 ≤ f p ∧ f p ≤ f 1) (ht : f 0 < f 1)
    (i : ℕ) {j u v : ℝ} (hj : 0 ≤ j) (hn : (i:ℝ)+1+j=(m:ℝ)+2)
    (hu : 0 < u) (hv : 0 < v) (e : (m+2:ℝ)*log v ≤ j*log u) :
    (m+2:ℝ)*v*dp (f ∘ move m) (i+2) 1 <
      ((i:ℝ)+2)*dp f (i+1) 1+j*u*dp f (i+2) 1 := by
  have hm : ∀ p ∈ unit, f p ≤ f 1 := fun p h => (hbox p h).2
  have hp : 0 < f 1 := (hbox 0 ⟨le_rfl,zero_le_one⟩).1.trans_lt ht
  have gc : Continuous (f ∘ move m) := hf.comp (continuous_move _)
  have mx : ∀ p ∈ unit, (f ∘ move m) p ≤ (f ∘ move m) 1 := by
    intro p h
    simp only [Function.comp_apply,move_one]
    exact hm _ (move_mem m h)
  induction i generalizing j u v with
  | zero =>
    obtain ⟨p,hp',eq⟩ := step_max gc 1
    obtain ⟨a,b⟩ := hbox _ (move_mem m hp')
    have c : f (move m p) = f 1 → 1-p < 1 := by
      intro h
      have hh := hp'.1.lt_of_ne (by
        intro hq
        rw [← hq,move_zero] at h
        exact ht.ne h)
      linarith
    have hx : 0 ≤ survive m p := rpow_nonneg (sub_nonneg.mpr hp'.2) _
    have z := two (n := (m+2:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (show j=(m+2:ℝ)-1 by rw [Nat.cast_zero] at hn; linarith) hu hv e
      (change_relation m hp') hx hp a b c
    have t := option_le hf hp' m 1
    rw [initial hf hm] at t
    rw [Nat.cast_zero,zero_add,eq,initial hf hm,initial gc mx,
      Function.comp_apply,Function.comp_apply,move_one]
    exact z.trans_le (add_le_add (by norm_num) (mul_le_mul_of_nonneg_left t (by positivity)))
  | succ i ih =>
    obtain ⟨p,hp',eq⟩ := step_max gc (i+2)
    rw [Nat.cast_succ,add_assoc] at hn
    have hpow := change_relation m hp'
    have hx : 0 ≤ survive m p := rpow_nonneg (sub_nonneg.mpr hp'.2) _
    have hpos := positive hf (a := 1) ⟨zero_le_one,le_rfl⟩ hp (i+1) 0
    have g := option_le hf hp' m (i+1)
    have d := option_le hf hp' m (i+2)
    have z := more (i := (i:ℝ)+1+1) (by positivity) hj (by linarith only [hn])
      hu hv e hpow hx hpos (hbox _ (move_mem m hp')).1
      (nonnegative hf ⟨zero_le_one,le_rfl⟩ hp (i+1) 1) g
      (H := dp (f ∘ move m) (i+2) 1)
      (fun t s ht' hs he => by
        rw [show (i:ℝ)+1+1=i+2 by ring]
        exact ih (by positivity) (by linarith only [hn]) ht' hs he)
    rw [Nat.cast_succ,eq,Function.comp_apply,show (i:ℝ)+1+2=i+1+1+1 by ring]
    exact z.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left d (by positivity)))

theorem finite (m : ℕ) (hf : Continuous f)
    (hbox : ∀ p ∈ unit, 0 ≤ f p ∧ f p ≤ f 1) (ht : f 0 < f 1) :
    (m+2:ℝ)*dp (f ∘ move m) (m+3) 1 < (m+3:ℝ)*dp f (m+2) 1 := by
  have z := weighted m hf hbox ht (m+1) (j := 0) (u := 1) (v := 1)
    le_rfl (by push_cast;ring) zero_lt_one zero_lt_one (by simp)
  rw [Nat.cast_succ,show (m:ℝ)+1+2=m+3 by ring,mul_one,
    zero_mul,zero_mul,add_zero] at z
  exact z

end
end Prophet58.One
