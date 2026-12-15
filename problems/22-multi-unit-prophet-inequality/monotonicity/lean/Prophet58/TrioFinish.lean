import Prophet58.TrioStep
import Prophet58.Seed

/-! The transition at 215 uses the strip comparison, whose left
endpoint is the last horizon covered by the finite table. -/
namespace Prophet58.Strip
noncomputable section
open Real Filter Topology

theorem drop (a : Trio.covers 0 211) (b : Certified) {T : ℕ} (ht : 3 ≤ T) :
    lowerGap T < val 3 T - val 3 (T+1) := by
  rcases le_or_gt T 214 with hu|hl
  · exact (Trio.weaker ht).trans (Trio.compare a ht hu)
  exact beyond b hl

theorem positive {T : ℕ} (h : 3 ≤ T) : 0 < lowerGap T := by
  have ht : (3:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-2 := by linarith
  unfold lowerGap
  positivity

theorem stronger {T : ℕ} (h : 3 ≤ T) : requested 3 T ≤ lowerGap T := by
  have ht : (3:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-2 := by linarith
  have q : 0 < (T:ℝ)+1 := by positivity
  rw [requested,Nat.cast_ofNat,show (T:ℝ)+1-3=T-2 by ring]
  have e : √(3/((T:ℝ)+1)/((T:ℝ)-2)) ≤ 10/((T:ℝ)-2) := by
    rw [Real.sqrt_le_iff,div_pow,div_div]
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht]
  rw [div_div] at e
  refine (mul_le_mul_of_nonneg_left e (show 0 ≤ 1/(1000*(T:ℝ)) by positivity)).trans_eq ?_
  rw [lowerGap]
  field_simp
  ring

def correction (T : ℕ) := 1/(200*(T-2:ℝ)) + 1/(200*(T-1:ℝ))

theorem difference {T : ℕ} (h : 3 ≤ T) :
    correction T-correction (T+1) = lowerGap T := by
  have t : (3:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-2 := by linarith
  rw [correction,correction,Nat.cast_succ,add_sub_cancel_right,
    show (T:ℝ)+1-2=T-1 by ring,lowerGap]
  rw [add_comm _ (1/(200*(T:ℝ))),add_sub_add_right_eq_sub]
  field_simp
  ring

theorem long_run (a : Trio.covers 0 211) (c : Certified) :
    StrictAnti (fun i : ℕ => val 3 (3+i)) ∧ Tendsto (val 3) atTop (𝓝 (beta 3)) ∧
    ∀ T, 3 ≤ T → beta 3 + correction T < val 3 T := by
  obtain ⟨u,v,_⟩ := limit_corollary (k := 3) (by decide)
    (fun n hn => (stronger hn).trans (drop a c hn).le)
  refine ⟨u,v,?_⟩
  have s : StrictAnti (fun i : ℕ => val 3 (3+i)-correction (3+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    rw [← Nat.add_assoc]
    have e := drop a c (show 3 ≤ 3+i by omega)
    rw [← difference (by omega)] at e
    linarith only [e]
  have f : Tendsto (fun i : ℕ => 3+i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => Nat.le_add_left i 3) tendsto_id
  have r (d : ℝ) (hd : d ≤ 3) :
      Tendsto (fun i : ℕ => 1/(200*((↑(3+i:ℕ):ℝ)-d))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have b : Tendsto (fun i : ℕ => correction (3+i)) atTop (𝓝 0) := by
    simpa only [zero_add] using (r 2 (by norm_num)).add (r 1 (by norm_num))
  intro T ht
  have le := le_of_tendsto ((v.comp f).sub b)
    ((eventually_ge_atTop (T-3+1)).mono fun _ hi => s.antitone hi)
  have lt := s (Nat.lt_succ_self (T-3))
  rw [sub_zero] at le
  have t := le.trans_lt lt
  simp only [Nat.add_sub_of_le ht] at t
  exact lt_sub_iff_add_lt.mp t

end
end Prophet58.Strip
