import Prophet58.SkewTerms
import Prophet58.HeatLimit

/-! An explicit correction above the tail limit. Keep the
harmonic term exact, even close to the diagonal. -/
namespace Prophet58.Skew
noncomputable section
open Real Filter Topology
variable {k n : ℕ}

theorem correct_step (hk : 0 < k) (hn : k ≤ n) (h : large k n) :
    correction k n-correction k (n+1) ≤ decrease k n := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have u : 0 < (n:ℝ)+1-k := by linarith only [(Nat.cast_le (α := ℝ)).mpr hn]
  have g := Bulk.increment_bound hk hn
  rw [requested,units u (by positivity) p] at g
  unfold correction decrease size
  have e  := Heat.move (min_k h) hn
  have f : (59/10000*√((k:ℝ)*((n:ℝ)+1-k)/(n+1))-144/1000)/(((n:ℝ)+1-k)*n) =
      5900/1000*((√((k:ℝ)*((n:ℝ)+1-k)/(n+1))/1000)/(((n:ℝ)+1-k)*n)) -
        144/1000*(1/(((n:ℝ)+1-k)*n)) := by ring
  rw [f]
  linarith only [g,e]

theorem conclusion (hk : 0 < k) (hn : k ≤ n) (h : large k n)
    (step : ∀ j, n ≤ j → decrease k j < val k j - val k (j+1)) :
    let L := ⨅ i : ℕ, val k (n+i)
    StrictAnti (fun i : ℕ => val k (n+i)) ∧
    Tendsto (val k) atTop (𝓝 L) ∧ L + correction k n < val k n := by
  let f := fun i : ℕ => val k (n+i)
  have d : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have a := Nat.le_add_right n i
    exact sub_pos.mp ((positive hk (hn.trans a) (persist h a)).trans (step _ a))
  have b : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact value_nn hk (hn.trans (Nat.le_add_right _ _))
  have hf := tendsto_atTop_ciInf d.antitone b
  refine ⟨d,?_,?_⟩
  · have he : (val k) =ᶠ[atTop] (fun j => f (j-n)) := by
      filter_upwards [eventually_ge_atTop n] with j hj
      simp only [f,Nat.add_sub_of_le hj]
    exact (hf.comp (tendsto_sub_atTop_nat n)).congr' he.symm
  have e : StrictAnti (fun i : ℕ => f i - correction k (n+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have a := Nat.le_add_right n i
    have z := (correct_step hk (hn.trans a) (persist h a)).trans_lt (step (n+i) a)
    simp only [f,← Nat.add_assoc]
    linarith only [z]
  have q : Tendsto (fun i : ℕ => n+i) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i) (fun _ => Nat.le_add_left _ _) tendsto_id
  have g : Tendsto (fun i : ℕ => Bulk.bonus k (n+i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (Bulk.bonus_range hk (hn.trans (Nat.le_add_right _ _))).1.le)
      (fun i => (Bulk.bonus_range hk (hn.trans (Nat.le_add_right _ _))).2)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp q))
  have c : Tendsto (fun i : ℕ => correction k (n+i)) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using
      (g.const_mul (59/50)).sub (((Heat.window_zero k).comp q).const_mul (144/1000))
  have u := le_of_tendsto (hf.sub c)
    ((eventually_ge_atTop 1).mono fun _ hi => e.antitone hi)
  have v := u.trans_lt (e (show 0 < 1 by decide))
  simp only [f,Nat.add_zero,sub_zero] at v
  exact lt_sub_iff_add_lt.mp v

end
end Prophet58.Skew
