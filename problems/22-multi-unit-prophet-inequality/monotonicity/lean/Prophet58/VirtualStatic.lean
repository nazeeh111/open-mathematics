import Prophet58.VirtualTest
import Prophet58.VirtualPay
import Prophet58.VirtualUnits

/-! The constant policy controls the case where the virtual excess is
already large. Its deficit is the first absolute central moment of the
beta label, divided by two and multiplied by the horizon. -/
namespace Prophet58.Virtual
noncomputable section
open Real Set Threshold

variable {n k m : ℕ} {a N K D : ℝ}

theorem fixed_plan (ha : a ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    ∃ R S, Plan n k R S ∧ ∀ u, a * R (cut u) = Beta.capped a n k * min a u := by
  induction n generalizing k with
  | zero => exact ⟨0,0,Plan.empty _,by intro u;simp [Beta.capped]⟩
  | succ n ih =>
    cases k with
    | zero =>
      exact ⟨0,point _ a,Plan.past _ _ ha,by intro u;simp [Beta.capped]⟩
    | succ k =>
      obtain ⟨R,S,hl,el⟩ := ih k
      obtain ⟨T,U,hr,er⟩ := ih (k+1)
      refine ⟨node a R T,blend a S U,Plan.step a ha hl hr,?_⟩
      intro u
      rw [node,Beta.capped,mix,show cut u a = min a u from rfl]
      linear_combination a * (el u)+(1-a) * (er u)

theorem cap_le_slots {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    Beta.capped u n k ≤ k := by
  induction n generalizing k with
  | zero => simp [Beta.capped]
  | succ n ih =>
    cases k with
    | zero => simp [Beta.capped]
    | succ k =>
      rw [Beta.capped,Nat.cast_succ]
      have d := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr hu.2)
      rw [Nat.cast_succ] at d
      linarith only [mul_le_mul_of_nonneg_left (ih k) hu.1,d]

theorem fixed_guarantee (ha : a ∈ Icc (0:ℝ) 1) (he : (n:ℝ)*a=k) (hn : 0 < n)
    (hk : 0 < k) : Beta.capped a n k/k ≤ val k n := by
  obtain ⟨R,S,f,v⟩ := fixed_plan ha n k
  have h : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h₀ : 0 < a := pos_of_mul_pos_right (h.trans_eq he.symm) (Nat.cast_nonneg _)
  apply f.guarantee hn hk
  intro u hu
  have t : a * Beta.capped u n k ≤ k * min a u := by
    rcases le_total a u with r|r
    · rw [min_eq_left r,mul_comm (k:ℝ)]
      apply mul_le_mul_of_nonneg_left _ ha.1
      exact cap_le_slots hu n k
    · rw [min_eq_right r,←he]
      have v₁ := (cap_range hu.1 hu.2 n k).2
      linarith only [mul_le_mul_of_nonneg_left v₁ ha.1]
  apply le_of_mul_le_mul_left _ h₀
  rw [v u,div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left t (cap_range ha.1 ha.2 n k).1]

theorem plain_inequality (x a b : ℝ) :
    mix x (2*b+2*b*a-b^2) (2*b*a-b^2) ≤
      4*b*min x a+(x-a)^2 := by
  unfold mix
  rcases le_total x a with h|h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (x-a+b)]
  · rw [min_eq_right h]
    linarith only [sq_nonneg (x-a-b)]

theorem spread_control (s : Units ((k:ℝ)+m+3) (k+1:ℝ) a D) :
    (k+1:ℝ)-Beta.capped a (k+m+3) (k+1) ≤ D/2 := by
  let b := D/((k:ℝ)+m+3)
  let u := 2*b+2*b*a-b^2
  let v := 2*b*a-b^2
  have h : a ∈ Icc (0:ℝ) 1 := ⟨s.ha.le,s.hu.le⟩
  have comp := supply_mono k (m+1) (f := fun x => mix x u v)
    (g := (4*b) • (fun x => min x a) + (fun x => (x-a)^2))
    (by unfold mix;fun_prop)
    (by change Continuous (fun x => 4*b*min x a+(x-a)^2); fun_prop)
    (fun x _ => plain_inequality x a b)
  rw [supplied,affine_avg,supply_add _ _
    (by change Continuous (fun x => 4*b*min x a);fun_prop) (by fun_prop),supply_mul,
    capped_mass _ _ h,show k+(m+1)+2=k+m+3 by omega,supplied] at comp
  have var := variance_beta s.mean h
  have e : b*((k:ℝ)+m+3) = D := div_mul_cancel₀ _ s.hn.ne'
  have f : b*D = a*(1-a) := by
    apply mul_left_cancel₀ s.hn.ne'
    linarith only [s.variance,congrArg (fun x : ℝ => x*D) e]
  have g : 0 < b := div_pos s.hd s.hn
  apply le_of_mul_le_mul_left _ g
  unfold u v at comp
  linarith only [comp,var,f,congrArg (fun x : ℝ => x*b) s.mean,
    congrArg (fun x : ℝ => x*b) e]

theorem static (s : Units ((k:ℝ)+m+3) (k+1:ℝ) a D) :
    ((k:ℝ)+1)*(1-val (k+1) (k+m+3)) ≤ D/2 := by
  have p := fixed_guarantee (n := k+m+3) (k := k+1) (a := a) ⟨s.ha.le,s.hu.le⟩
    (by push_cast;exact s.mean) (by omega) (by omega)
  rw [Nat.cast_succ,div_le_iff₀ s.hk] at p
  linarith only [p,spread_control s]

end
end Prophet58.Virtual
