import Prophet58.QuartStep
import Prophet58.RebateTail
import Prophet58.Seed

/-! The transition at 119 uses the strip comparison, whose left
endpoint is the last horizon covered by the finite table. -/
namespace Prophet58.Rebate
noncomputable section
open Real Filter Topology

theorem weaker {T : ℕ} (h : 4 ≤ T) : lowerGap T < 1/(16*T*(T-3:ℝ)) := by
  have ht : (4:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-3 := by linarith
  rw [lowerGap,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [ht]

theorem drop (grid : Moment.Jet.cover 8 0 0 2 = true) (a : Quart.covers 0 114) (b : Certified) {T : ℕ} (ht : 4 ≤ T) :
    lowerGap T < val 4 T - val 4 (T+1) := by
  rcases le_or_gt T 118 with hu|hl
  · exact (weaker ht).trans (Quart.compare a ht hu)
  exact beyond grid b hl

theorem positive {T : ℕ} (h : 4 ≤ T) : 0 < lowerGap T := by
  have ht : (4:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-3 := by linarith
  unfold lowerGap
  positivity

theorem stronger {T : ℕ} (h : 4 ≤ T) : requested 4 T ≤ lowerGap T := by
  have ht : (4:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-3 := by linarith
  have q : 0 < (T:ℝ)+1 := by positivity
  rw [requested,Nat.cast_ofNat,show (T:ℝ)+1-4=T-3 by ring]
  have e : √(4/((T:ℝ)+1)/((T:ℝ)-3)) ≤ 20/((T:ℝ)-3) := by
    rw [Real.sqrt_le_iff,div_pow,div_div]
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht]
  rw [div_div] at e
  refine (mul_le_mul_of_nonneg_left e (show 0 ≤ 1/(1000*(T:ℝ)) by positivity)).trans_eq ?_
  rw [lowerGap]
  field_simp
  ring

def correction (T : ℕ) : ℝ :=
  1/(150*((T:ℝ)-3)) + 1/(150*((T:ℝ)-2)) + 1/(150*((T:ℝ)-1))

theorem difference {T : ℕ} (h : 4 ≤ T) :
    correction T-correction (T+1) = lowerGap T := by
  have t : (4:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-3 := by linarith
  rw [correction,correction,Nat.cast_succ,add_sub_cancel_right,
    show (T:ℝ)+1-3=T-2 by ring,show (T:ℝ)+1-2=T-1 by ring,lowerGap]
  rw [show ∀ a b c d : ℝ, a+b+c-(b+c+d)=a-d by intros;ring]
  field_simp
  ring

theorem long_run (grid : Moment.Jet.cover 8 0 0 2 = true) (a : Quart.covers 0 114) (c : Certified) :
    StrictAnti (fun i : ℕ => val 4 (4+i)) ∧ Tendsto (val 4) atTop (𝓝 (beta 4)) ∧
    ∀ T, 4 ≤ T → beta 4 + correction T < val 4 T := by
  obtain ⟨u,v,_⟩ := limit_corollary (k := 4) (by decide)
    (fun n hn => (stronger hn).trans (drop grid a c hn).le)
  refine ⟨u,v,?_⟩
  have s : StrictAnti (fun i : ℕ => val 4 (4+i)-correction (4+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    rw [← Nat.add_assoc]
    have e := drop grid a c (show 4 ≤ 4+i by omega)
    rw [← difference (by omega)] at e
    linarith only [e]
  have f : Tendsto (fun i : ℕ => 4+i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => Nat.le_add_left i 4) tendsto_id
  have r (d : ℝ) (hd : d ≤ 4) :
      Tendsto (fun i : ℕ => 1/(150*((↑(4+i:ℕ):ℝ)-d))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have b : Tendsto (fun i : ℕ => correction (4+i)) atTop (𝓝 0) := by
    simpa only [zero_add] using ((r 3 (by norm_num)).add (r 2 (by norm_num))).add (r 1 (by norm_num))
  intro T ht
  have le := le_of_tendsto ((v.comp f).sub b)
    ((eventually_ge_atTop (T-4+1)).mono fun _ hi => s.antitone hi)
  have lt := s (Nat.lt_succ_self (T-4))
  rw [sub_zero] at le
  have t := le.trans_lt lt
  simp only [Nat.add_sub_of_le ht] at t
  exact lt_sub_iff_add_lt.mp t

end
end Prophet58.Rebate
