import Prophet58.RegretTree
import Prophet58.VirtualComplete

/-! The excess infimum is attained. The unweighted comparison identifies
the previously defined minimum over pooled virtual cutoffs. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


variable {k m : ℕ} {s : ℝ}

theorem attain (k m : ℕ) (hs : s ∈ unit) :
    ∃ R S, Virtual.Plan (k+m+2) (k+1) R S ∧ below k m s (R+S) ∧
      S (fun x => x) = value (k+1) (k+m+2) s := by
  obtain ⟨B⟩ := balance k m hs
  let R := plan B.rates (k+1) (m+1)
  obtain ⟨S,h,he⟩ := realization B.rates B.rates_in (avg_unit B.pos_past) (k+1) (m+1)
  rw [show k+1+(m+1)=k+m+2 by omega] at h
  have w : S (fun _ => 1) = B.past 1 := by
    have l := h.length
    rw [Pi.add_apply,B.compute] at l
    have r := B.total 1
    change (∑ i, B.live i 1)+B.past 1 = s*supply k m (fun _ => 1) +
      (1-s)*((k:ℝ)+m+2)*1 at r
    simp only [mul_one,unit_mass,Nat.cast_add,Nat.cast_ofNat] at l r
    linarith only [l,r]
  have v : below k m s (R+S) := by
    intro f hf
    let g : Threshold.Test := ⟨f,hf.cont⟩
    rw [Pi.add_apply,he,w]
    unfold R
    rw [B.compute]
    exact (add_le_add (Finset.sum_le_sum fun i _ => support (B.pos i) g hf)
      (support B.pos_past g hf)).trans_eq (B.total g)
  refine ⟨R,S,h,v,le_antisymm ?_ (weak h v)⟩
  rw [he,w]
  exact (avg_total B.pos_past).le.trans B.fee

def costs (k m : ℕ) (s : ℝ) : Set ℝ :=
  {v | ∃ R S, Virtual.Plan (k+m+2) (k+1) R S ∧ below k m s (R+S) ∧ S (fun x => x) = v}

theorem minimum (k m : ℕ) (hs : s ∈ unit) :
    IsLeast (costs k m s) (value (k+1) (k+m+2) s) := by
  refine ⟨attain k m hs,?_⟩
  rintro _ ⟨R,S,h,w,rfl⟩
  exact weak h w

theorem records (k m : ℕ) : costs k (m+1) 1 = Virtual.records k m := by
  have e (T : Functional) : below k (m+1) 1 T ↔ Virtual.Below k m T := by
    simp only [below,Virtual.Below,pool,supplied,one_mul,sub_self,zero_mul,add_zero]
  simp only [costs,Virtual.records,e,show k+(m+1)+2=k+m+3 by omega]

theorem excess (k m : ℕ) : value (k+1) (k+m+3) 1 = Virtual.minimum k m := by
  have h := minimum k (m+1) (s := 1) ⟨zero_le_one,le_rfl⟩
  rw [records,show k+(m+1)+2=k+m+3 by omega] at h
  exact h.csInf_eq.symm

end
end Prophet58.Regret

/-! The zero set gives the infimum over all nonnegative finite-mean laws,
even though the support function uses laws bounded by one. -/
namespace Prophet58.Regret
noncomputable section
open Set MeasureTheory Threshold


open Filter Topology
variable {k m : ℕ} {s : ℝ}

theorem no_gap (hs : s ∈ unit) (h : s ≤ val (k+1) (k+m+2)) :
    value (k+1) (k+m+2) s = 0 := by
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ ?_) (zero_le _ _ hs)
  rintro _ (rfl|⟨L,_,rfl⟩)
  · exact le_rfl
  · have hp := L.positive.trans_le (prophet_min L (k+m+1) k)
    exact sub_nonpos.mpr ((le_div_iff₀ hp).mp (h.trans (val_upper L _ _)))

theorem ratio (hs : s ∈ unit) (h : value (k+1) (k+m+2) s = 0) :
    s ≤ val (k+1) (k+m+2) := by
  obtain ⟨A⟩ := maximizer k m
  let f := fun n : ℕ => fun x => min ((n:ℝ)*x) (A.f x)
  have cf (n : ℕ) : Continuous (f n) := (continuous_const.mul continuous_id).min A.cont
  have b (n : ℕ) (q : ℝ) (hq : q ∈ unit) : |f n q| ≤ A.f 1 := by
    have z : 0 ≤ f n q := le_min (mul_nonneg (Nat.cast_nonneg _) hq.1)
      (A.nn.trans (A.mono hq.1))
    rw [abs_of_nonneg z]
    exact (min_le_right _ _).trans (A.mono hq.2)
  have l (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => f n q) atTop (𝓝 (A.f q)) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (A.f q / q)
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (min_eq_right ((div_le_iff₀ hq.1).mp (hn.le.trans (by exact_mod_cast hi)))).symm
  have y := supply_limit k m (B := A.f 1) cf b l
  rw [A.sharp,← one_div,le_div_iff₀ A.fee_pos]
  apply le_of_tendsto' (y.const_mul s)
  intro n
  have u : Under k (m+1) (matrix A.f) (f n) :=
    fun _ hj _ hb _ hq => (min_le_right _ _).trans (supports A.cont k (m+1) _ hj _ hb _ hq)
  have w := cap_dual hs (cf n) u (Nat.cast_nonneg n) (fun _ _ => min_le_left _ _)
  have p : f n 0 = 0 := by simp only [f,mul_zero,min_eq_left A.nn]
  simpa only [pool,p,h,A.root,mul_zero,add_zero] using w

theorem criterion (k m : ℕ) (hs : s ∈ unit) :
    0 ∈ costs k m s ↔ s ≤ val (k+1) (k+m+2) := by
  constructor
  · intro x
    exact ratio hs (le_antisymm ((minimum k m hs).2 x) (zero_le _ _ hs))
  · intro x
    have a := (minimum k m hs).1
    rwa [no_gap hs x] at a

end
end Prophet58.Regret

/-! Additive sharp comparison, attainment of the virtual minimum and
the exact relation to the two original policy models. -/
namespace Prophet58.IID
noncomputable section
open MeasureTheory Set

def difference (k n : ℕ) (s : ℝ) := sSup (insert (0:ℝ)
  ((fun L : Law => s*(∫ w, sSup (topKSums w k) ∂draws L n) - sSup (rewards L n k)) ''
    {L | Regret.bounded L}))

variable {k n : ℕ} {s : ℝ}

theorem difference_eq (hn : k ≤ n) (s : ℝ) :
    difference k n s = Regret.value k n s := by
  unfold difference Regret.value Regret.gaps
  simp_rw [fun L => original_prophet L hn,fun L => (optimal L n k).csSup_eq]

theorem difference_minimum (hk : 1 ≤ k) (hn : k < n) (hs : s ∈ Icc (0:ℝ) 1) :
    IsLeast (Regret.costs (k-1) (n-k-1) s) (difference k n s) ∧
    (difference k n s = 0 ↔ s ≤ ratioInf k n) := by
  obtain ⟨i,j,rfl,rfl⟩ : ∃ i j : ℕ, k=i+1 ∧ n=i+j+2 :=
    ⟨k-1,n-k-1,by omega,by omega⟩
  rw [difference_eq hn.le,original hn.le,
    show i+j+2-(i+1)-1=j by omega,Nat.add_sub_cancel]
  exact ⟨Regret.minimum i j hs,Regret.ratio hs,Regret.no_gap hs⟩

theorem difference_seeded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hk : 1 ≤ k) (hn : k < n) (hs : s ∈ Icc (0:ℝ) 1) :
    let A := sSup (insert (0:ℝ)
      ((fun L : Law => s*(∫ w, sSup (topKSums w k) ∂draws L n) -
        sSup (seededRewards ν L n k)) '' {L | Regret.bounded L}))
    IsLeast (Regret.costs (k-1) (n-k-1) s) A ∧
      (A = 0 ↔ s ≤ seededValue ν k n) := by
  have e (L : Law) : sSup (seededRewards ν L n k) = sSup (rewards L n k) :=
    (seeded_optimal ν L n k).csSup_eq.trans (optimal L n k).csSup_eq.symm
  simp_rw [e,seeded_original]
  exact difference_minimum hk hn hs

theorem additive_exact (hk : 1 ≤ k) (hn : k+2 ≤ n) :
    difference k n 1 = Virtual.excess k n := by
  obtain ⟨i,j,rfl,rfl⟩ := Virtual.parameters hk hn
  rw [difference_eq (by omega : i+1 ≤ i+j+3),Virtual.exact_excess]
  exact Regret.excess _ _

end
end Prophet58.IID
