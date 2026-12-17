import Prophet58.VirtualTree
import Prophet58.LayerPay

/-! Truncation at the kth virtual acceptance. Integrated coverage on
live positions is earned by an admissible rule for any original law. -/
namespace Prophet58.Virtual
noncomputable section
open Set MeasureTheory Threshold

def cut (u : ℝ) (p : ℝ) := min p u

variable {R S : Functional} {n k : ℕ}

theorem Plan.online_bound (h : Plan n k R S) (L : Law) :
    R (integrated L) ≤ online L n k := by
  induction h with
  | empty j => exact online_nonnegative L _ _
  | past i p hp => exact online_nonnegative L _ _
  | @step i j r s t u p hp _ _ l b =>
    have e := (Threshold.rows L (i+1) (j+1)).2.2 i (by omega) j (by omega) p hp
    rw [Threshold.line,le_sub_iff_add_le] at e
    exact (add_le_add le_rfl (mix_mono hp.1 hp.2 l b)).trans e

theorem Plan.layers (h : Plan n k R S) (L : Law) :
    Integrable (fun t => R (cut (freq L t))) heights ∧
    (∫ t, R (cut (freq L t)) ∂heights) = R (integrated L) := by
  induction h with
  | empty | past => simp
  | @step i j r s t u p hp _ _ l b =>
    have part : (fun y => cut (freq L y) p) = portion L p := by
      funext y
      simp only [cut,portion,max_eq_left hp.1]
    have lh := l.1.const_mul p
    have rh := b.1.const_mul (1-p)
    have fin : Integrable (fun y => cut (freq L y) p) heights :=
      by rw [part];exact part_int L p
    have combo : Integrable
        (fun x => p*r (cut (freq L x))+(1-p)*t (cut (freq L x))) heights :=
      lh.add rh
    refine ⟨fin.add combo,?_⟩
    simp only [node,mix]
    rw [integral_add fin combo,integral_add lh rh,integral_const_mul,
      integral_const_mul,l.2,b.2,part,integrated]

theorem Plan.guarantee (h : Plan n k R S) (hn : 0 < n) (hk : 0 < k)
    {r : ℝ} (hu : ∀ u ∈ Icc (0:ℝ) 1, r * Beta.capped u n k ≤ R (cut u)) :
    r ≤ val k n := by
  apply val_lower
  intro L
  have po : 0 < prophet L n k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
    exact L.positive.trans_le (prophet_min L i j)
  rw [le_div_iff₀ po]
  have e := integral_mono ((prophet_integrable L n k).const_mul r) (h.layers L).1
    (fun t => hu (freq L t) (freq_range L t))
  rw [integral_const_mul,(h.layers L).2] at e
  exact e.trans (h.online_bound L)

end
end Prophet58.Virtual
