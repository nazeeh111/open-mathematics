import Prophet58.BulkLimit
import Prophet58.Seed

/-! A lower bound above the limit using only the part of the
sequence where the increment estimate has been established. -/
namespace Prophet58.Channel
noncomputable section
open Real Filter Topology Bulk
variable {k n : ℕ}

theorem long_limit (hk : 0 < k) (hn : k ≤ n)
    (step : ∀ j, n ≤ j → 2*requested k j < val k j - val k (j+1)) :
    let L := ⨅ i : ℕ, val k (n+i)
    StrictAnti (fun i : ℕ => val k (n+i)) ∧
    Tendsto (val k) atTop (𝓝 L) ∧ L + 2/5*bonus k n < val k n := by
  let f := fun i : ℕ => val k (n+i)
  have h : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have a := Nat.le_add_right n i
    have b := requested_pos hk (hn.trans a)
    exact sub_pos.mp ((by positivity : 0 < 2*requested k (n+i)).trans (step _ a))
  have b : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact value_nn hk (hn.trans (Nat.le_add_right _ _))
  have hf := tendsto_atTop_ciInf h.antitone b
  refine ⟨h,?_,?_⟩
  · have he : (val k) =ᶠ[atTop] (fun j => f (j-n)) := by
      filter_upwards [eventually_ge_atTop n] with j hj
      simp only [f,Nat.add_sub_of_le hj]
    exact (hf.comp (tendsto_sub_atTop_nat n)).congr' he.symm
  have e : StrictAnti (fun i : ℕ => f i - 2/5*bonus k (n+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have z := increment_bound hk (hn.trans (Nat.le_add_right n i))
    have s := step (n+i) (Nat.le_add_right n i)
    simp only [f,← Nat.add_assoc]
    linarith only [z,s]
  have q : Tendsto (fun i : ℕ => ((n+i:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    exact Nat.cast_le.mpr (Nat.le_add_left i n)
  have g : Tendsto (fun i : ℕ => bonus k (n+i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (bonus_range hk (hn.trans (Nat.le_add_right _ _))).1.le)
      (fun i => (bonus_range hk (hn.trans (Nat.le_add_right _ _))).2)
      (tendsto_const_nhds.div_atTop q)
  have g' : Tendsto (fun i : ℕ => 2/5*bonus k (n+i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ)/5)).mul g
  have u := le_of_tendsto (hf.sub g')
    ((eventually_ge_atTop 1).mono fun _ hi => e.antitone hi)
  have v := u.trans_lt (e (show 0 < 1 by decide))
  simp only [f,Nat.add_zero,sub_zero] at v
  exact lt_sub_iff_add_lt.mp v

theorem law_limit (hk : 0 < k) (hn : k ≤ n)
    (step : ∀ j, n ≤ j → 2*requested k j < val k j - val k (j+1)) :
    let L := ⨅ i : ℕ, IID.ratioInf k (n+i)
    StrictAnti (fun i : ℕ => IID.ratioInf k (n+i)) ∧
    Tendsto (IID.ratioInf k) atTop (𝓝 L) ∧ L + 2/5*bonus k n < IID.ratioInf k n := by
  obtain ⟨s,e,u⟩ := long_limit hk hn step
  have eq (i : ℕ) := IID.original (hn.trans (Nat.le_add_right n i))
  have v : val k =ᶠ[atTop] IID.ratioInf k :=
    (eventually_ge_atTop k).mono fun _ hj => (IID.original hj).symm
  dsimp only
  rw [IID.original hn]
  simp only [eq]
  exact ⟨s,e.congr' v,u⟩

end
end Prophet58.Channel
