import Prophet58.MeshScale
import Prophet58.MeshData
import Prophet58.Limit

/-! Uniform bounds for all one-choice horizons in the original experiment. -/

namespace Prophet58.Mesh
noncomputable section
open Real Filter Topology

theorem large {n : ℕ} (hn : 10 ≤ n) :
    1/(100*(n:ℝ)^2) < val 1 n - val 1 (n+1) := by
  obtain ⟨a,A⟩ := exists_boundary (show 2 ≤ n by omega)
  obtain ⟨b,B⟩ := exists_boundary (show 2 ≤ n+1 by omega)
  obtain ⟨c,C⟩ := exists_boundary (show 2 ≤ 10 by decide)
  have ha := (Check.threshold C).trans (C.mono A hn)
  have h : (10:ℝ) ≤ n := by exact_mod_cast hn
  rw [A.identity,B.identity]
  exact convert_ratio h ha A.upper ((margin h).trans (gap A B))

theorem drop {n : ℕ} (h : 1 ≤ n) :
    1/(100*(n:ℝ)^2) < val 1 n - val 1 (n+1) := by
  rcases le_or_gt n 9 with p|p
  · exact Check.early h p
  · exact large p

theorem stronger {n : ℕ} (h : 1 ≤ n) :
    requested 1 n ≤ 1/(100*(n:ℝ)^2) := by
  have t : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h)
  rw [requested,Nat.cast_one,add_sub_cancel_right]
  have u : √(1/(((n:ℝ)+1)*n)) ≤ 1/n := by
    rw [Real.sqrt_le_iff,div_pow,one_pow]
    refine ⟨by positivity,?_⟩
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [t]
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1/(1000*(n:ℝ)))).trans ?_
  rw [div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [sq_nonneg (n:ℝ)]

def correction (n : ℕ) := 1/(100*(n:ℝ))

theorem difference {n : ℕ} (h : 1 ≤ n) :
    correction n-correction (n+1) ≤ 1/(100*(n:ℝ)^2) := by
  have t : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h)
  rw [correction,correction,Nat.cast_succ]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]

theorem long_run :
    StrictAnti (fun i : ℕ => val 1 (1+i)) ∧ Tendsto (val 1) atTop (𝓝 (beta 1)) ∧
    ∀ n, 1 ≤ n → beta 1 + correction n < val 1 n := by
  obtain ⟨u,v,_⟩ := limit_corollary (k := 1) (by decide)
    (fun _ h => (stronger h).trans (drop h).le)
  refine ⟨u,v,?_⟩
  have s : StrictAnti (fun i : ℕ => val 1 (1+i)-correction (1+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    rw [← Nat.add_assoc]
    have e := (difference (show 1 ≤ 1+i by omega)).trans_lt (drop (by omega))
    linarith only [e]
  have f : Tendsto (fun i : ℕ => 1+i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => Nat.le_add_left i 1) tendsto_id
  have r : Tendsto (fun i : ℕ => 100*(↑(1+i:ℕ):ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have b : Tendsto (fun i : ℕ => correction (1+i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r
  intro n hn
  have le := le_of_tendsto ((v.comp f).sub b)
    ((eventually_ge_atTop (n-1+1)).mono fun _ hi => s.antitone hi)
  have lt := s (Nat.lt_succ_self (n-1))
  rw [sub_zero] at le
  have t := le.trans_lt lt
  simp only [Nat.add_sub_of_le hn] at t
  exact lt_sub_iff_add_lt.mp t

end
end Prophet58.Mesh

namespace Prophet58.IID
noncomputable section
open Filter Topology

theorem one_choice {T : ℕ} (h : 1 ≤ T) :
    1/(100*(T:ℝ)^2) < ratioInf 1 T - ratioInf 1 (T+1) := by
  rw [original h,original (by omega : 1 ≤ T+1)]
  exact Mesh.drop h

theorem one_requested {T : ℕ} (h : 1 ≤ T) :
    requested 1 T < ratioInf 1 T-ratioInf 1 (T+1) :=
  (Mesh.stronger h).trans_lt (one_choice h)

theorem one_seeded_gap {Ω : Type} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ν] {T : ℕ} (h : 1 ≤ T) :
    1/(100*(T:ℝ)^2) < seededValue ν 1 T - seededValue ν 1 (T+1) := by
  rw [seeded_original,seeded_original]
  exact one_choice h

theorem one_limit :
    let b := ⨅ i : ℕ, ratioInf 1 (1+i)
    StrictAnti (fun i : ℕ => ratioInf 1 (1+i)) ∧
    Tendsto (ratioInf 1) atTop (𝓝 b) ∧
    ∀ T : ℕ, 1 ≤ T → b + 1/(100*(T:ℝ)) < ratioInf 1 T := by
  obtain ⟨s,e,u⟩ := Mesh.long_run
  have eq (i : ℕ) := original (show 1 ≤ 1+i by omega)
  have g : (⨅ i : ℕ, ratioInf 1 (1+i)) = beta 1 := by simp only [beta,eq]
  have v : val 1 =ᶠ[atTop] ratioInf 1 :=
    (eventually_ge_atTop 1).mono fun _ h => (original h).symm
  dsimp only
  rw [g]
  refine ⟨?_,e.congr' v,?_⟩
  · simpa only [eq] using s
  · intro T h
    rw [original h]
    exact u T h

end
end Prophet58.IID
