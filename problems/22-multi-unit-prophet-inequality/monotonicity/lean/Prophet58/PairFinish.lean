import Prophet58.PairTail
import Prophet58.BandStep
import Prophet58.Seed

/-! Assemble the two-choice proof from the early steps, the certified
moderate horizons, and the shifted quadratic comparison. -/
namespace Prophet58.Pair
noncomputable section
open Real Filter Topology

def lowerGap (T : ℕ) : ℝ := 1/(500*T*(T-1:ℝ))

theorem first_three {T : ℕ} (hl : 2 ≤ T) (hu : T ≤ 4) :
    lowerGap T < val 2 T - val 2 (T+1) := by
  obtain ⟨a,b,c⟩ := IID.early (K := 2) (by decide)
  rw [IID.original le_rfl,IID.original (by omega : 2 ≤ 2+1)] at a
  rw [IID.original (by omega : 2 ≤ 2+1),IID.original (by omega : 2 ≤ 2+2)] at b
  rw [IID.original (by omega : 2 ≤ 2+2),IID.original (by omega : 2 ≤ 2+3)] at c
  rcases (show T=2 ∨ T=3 ∨ T=4 by omega) with rfl|rfl|rfl
  · refine lt_of_lt_of_le ?_ a
    norm_num [lowerGap]
  · refine lt_of_lt_of_le ?_ b.le
    norm_num [lowerGap]
  · norm_num [lowerGap] at c ⊢; exact c

theorem beyond {T : ℕ} (h : 255 ≤ T) :
    lowerGap T < val 2 T - val 2 (T+1) := by
  obtain ⟨m,hm,e⟩ : ∃ m : ℕ, 252 ≤ m ∧ T=1+m+2 := ⟨T-3,by omega,by omega⟩
  obtain ⟨C⟩ := calibration 1 m
  let z := deficit C.t - cost (m+2) C.t
  have u : 1/500 < z := slack hm C
  have a : lowerGap T < z/((m+2:ℝ)*(1+m+2:ℝ)) := by
    rw [lowerGap,e]
    push_cast
    rw [show (500:ℝ)*(1+m+2)*(1+m+2-1) =
      500*((m+2:ℝ)*(1+m+2:ℝ)) by ring,← div_div]
    exact div_lt_div_of_pos_right u (by positivity)
  have b : lowerGap T < z/(m+2:ℝ) := by
    refine a.trans_le (div_le_div_of_nonneg_left ((show (0:ℝ) ≤ 1/500 by norm_num).trans u.le) (by positivity) ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have d := C.comparison
  rw [e] at a b ⊢
  dsimp only at d
  rw [Nat.cast_one] at d
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_right (lt_min a b) _).trans_le
    (by rw [add_comm]; exact d))

theorem drop (h : Band.covers 2 252) {T : ℕ} (ht : 2 ≤ T) :
    lowerGap T < val 2 T - val 2 (T+1) := by
  rcases le_or_gt T 4 with hu|hl
  · exact first_three ht hu
  rcases le_or_gt T 254 with hu|hl'
  · exact Band.compare (by omega) hu (h _ (by omega) (by omega))
      (h _ (by omega) (by omega))
  exact beyond hl'

theorem positive {T : ℕ} (h : 2 ≤ T) : 0 < lowerGap T := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-1 := by linarith
  unfold lowerGap
  positivity

theorem stronger {T : ℕ} (h : 2 ≤ T) : requested 2 T ≤ lowerGap T := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-1 := by linarith
  have q : 0 < (T:ℝ)+1 := by positivity
  rw [requested,Nat.cast_ofNat,show (T:ℝ)+1-2=T-1 by ring]
  have e : √(2/((T:ℝ)+1)/((T:ℝ)-1)) ≤ 2/((T:ℝ)-1) := by
    rw [Real.sqrt_le_iff,div_pow,div_div]
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht]
  rw [div_div] at e
  refine (mul_le_mul_of_nonneg_left e (show 0 ≤ 1/(1000*(T:ℝ)) by positivity)).trans_eq ?_
  rw [lowerGap]
  field_simp
  ring

def tailCorrection (T : ℕ) := 1/(500*(T-1:ℝ))

theorem difference {T : ℕ} (h : 2 ≤ T) :
    tailCorrection T-tailCorrection (T+1) = lowerGap T := by
  have t : (2:ℝ) ≤ T := by exact_mod_cast h
  have p : 0 < (T:ℝ)-1 := by linarith
  rw [tailCorrection,tailCorrection,Nat.cast_succ,add_sub_cancel_right,lowerGap]
  field_simp
  ring

theorem long_run (h : Band.covers 2 252) :
    StrictAnti (fun i : ℕ => val 2 (2+i)) ∧ Tendsto (val 2) atTop (𝓝 (beta 2)) ∧
    ∀ T, 2 ≤ T → beta 2 + tailCorrection T < val 2 T := by
  obtain ⟨u,v,_⟩ := limit_corollary (k := 2) (by decide)
    (fun n hn => (stronger hn).trans (drop h hn).le)
  refine ⟨u,v,?_⟩
  have s : StrictAnti (fun i : ℕ => val 2 (2+i)-tailCorrection (2+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    rw [← Nat.add_assoc]
    have e := drop h (show 2 ≤ 2+i by omega)
    rw [← difference (by omega)] at e
    linarith only [e]
  have f : Tendsto (fun i : ℕ => 2+i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => Nat.le_add_left i 2) tendsto_id
  have r : Tendsto (fun i : ℕ => 500*((↑(2+i:ℕ):ℝ)-1)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have b : Tendsto (fun i : ℕ => tailCorrection (2+i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r
  intro T ht
  have le := le_of_tendsto ((v.comp f).sub b)
    ((eventually_ge_atTop (T-2+1)).mono fun _ hi => s.antitone hi)
  have lt := s (Nat.lt_succ_self (T-2))
  rw [sub_zero] at le
  have t := le.trans_lt lt
  simp only [Nat.add_sub_of_le ht] at t
  exact lt_sub_iff_add_lt.mp t

end
end Prophet58.Pair
