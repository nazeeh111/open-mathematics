import Cubic.First
import Cubic.Group

/-! Identify the third and sixth moments which meet in the second
Hölder step. Both sides of an edge are treated independently of
the chosen orientation in the input. -/
noncomputable section
namespace Cubic.Stability
open Edges Finset Single Pair

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
  {E : Edges V} {w t u v : V} {κ σ : Price S} {η : ℝ}
  {W : Matrix S S ℝ} {μ : S → ℝ} {m : V → S → ℝ}

def HasRatio (κ σ : Price S) (W : Matrix S S ℝ) (μ : S → ℝ) (η : ℝ)
    (E : Edges V) (m : V → S → ℝ) (t : V) (n : ℕ) (b : S → ℝ) : Prop :=
  ∃ i ∈ (univ : Finset V).disjSum (E.drop t),
    Ratio (fun y => factors κ (E.drop t) (after E W μ m t y) i)
      (p E t i) (adjusted κ σ E m t η i) n b

private theorem orient_ratio (a : Fees κ σ W μ η) (hv : Valid E m μ)
    (ht : E.deg t = 3) (mt : m t = μ)
    (huv : (E.drop t).Adj u v) (hu : E.Adj t u) (hn : ¬ E.Adj t v)
    (dv : E.deg v = 3) (mv : m v = μ) {n : ℕ} {b : S → ℝ}
    (hr : Ratio (fun y => κ (tilt W (m u) y) μ (E.deg u - 1) 3)
      (1 / ((3 * (E.deg u - 1) : ℕ) : ℝ))
      (κ (m u) μ (E.deg u) 3 * σ μ (m u) 3 (E.deg u)) n b) :
    HasRatio κ σ W μ η E m t n b := by
  obtain ⟨_,hut,hvt⟩ := adj_drop.mp huv
  have rev (F : Edges V) (g : V → S → ℝ) : edgeFee κ F g (v,u) = edgeFee κ F g (u,v) :=
    a.price.symm _ _ _ _
  rcases huv with h | h
  · refine ⟨.inr (u,v),inr_mem_disjSum.mpr h,?_⟩
    simp only [factors,p,adjusted,q,Sum.elim_inr,saving,pEnd,qEnd,after,edgeFee,
      hut,hvt,hu,hn,if_false,if_true,and_false,mul_one,one_mul,add_zero,mt,mv,dv,ht,
      deg_drop_adj hv.simple hu, deg_drop_far hv.simple hvt hn]
    exact hr
  · refine ⟨.inr (v,u),inr_mem_disjSum.mpr h,?_⟩
    simp only [factors,p,adjusted,q,Sum.elim_inr,rev]
    simp only [saving,pEnd,qEnd,after,edgeFee,hut,hvt,hu,hn,if_false,if_true,
      false_and,one_mul,zero_add,mt,mv,dv,ht,deg_drop_adj hv.simple hu,
      deg_drop_far hv.simple hvt hn]
    exact hr

theorem Site.valid (s : Site E m μ w t) (h : Normal W μ) (hv : Valid E m μ)
    (x : S) : Valid (E.drop w) (after E W μ m w x) μ :=
  after_valid h hv (fun v h' ht => (s.first v (.inr (.inl h'))).2.2 (ht.mono (drop_sub _ _))) x

omit [Fintype S] in
theorem Site.center (s : Site E m μ w t) (hv : Valid E m μ) (W : Matrix S S ℝ) (x : S) :
    (E.drop w).deg t = 3 ∧ after E W μ m w x t = μ := by
  rw [deg_drop_far hv.simple s.ne.symm s.apart,after,if_neg s.ne.symm,if_neg s.apart]
  exact ⟨(s.second t (.inl rfl)).1,(s.second t (.inl rfl)).2.1⟩

private theorem third_neighbor (he : E.Simple) (ht : E.deg u = 3)
    (hw : E.Adj w u) (hv : E.Adj t u) (hn : w ≠ t) :
    ∃ v, E.Adj u v ∧ v ≠ w ∧ v ≠ t := by
  have hw' := mem_nbr.mpr hw.symm
  have ht' : t ∈ (E.nbr u).erase w := mem_erase.mpr ⟨hn.symm,mem_nbr.mpr hv.symm⟩
  have hp : 0 < (((E.nbr u).erase w).erase t).card := by
    rw [card_erase_of_mem ht',card_erase_of_mem hw',card_nbr he,ht]
    decide
  obtain ⟨v,hv⟩ := card_pos.mp hp
  obtain ⟨hvt,hv⟩ := mem_erase.mp hv
  obtain ⟨hvw,hv⟩ := mem_erase.mp hv
  exact ⟨v,mem_nbr.mp hv,hvw,hvt⟩

theorem Site.common_ratio (a : Fees κ σ W μ η) (hv : Valid E m μ) (s : Site E m μ w t)
    {x : S} (hx : 0 < μ x) :
    HasRatio κ σ W μ η (E.drop w) (after E W μ m w x) t 3 (conditional W μ x) := by
  obtain ⟨u,hwu,htu⟩ := s.common
  obtain ⟨du,mu,_⟩ := s.first u (.inr (.inl hwu))
  obtain ⟨v,huv,hvw,hvt⟩ := third_neighbor hv.simple du hwu htu s.ne
  obtain ⟨dv,mv,_⟩ := s.first v (.inr (.inr ⟨u,hwu,huv⟩))
  have huw := (hwu.ne hv.simple).symm
  have hut := (htu.ne hv.simple).symm
  have hn : ¬ E.Adj w v := fun he => (s.first w (.inl rfl)).2.2 ⟨u,v,hwu,he,huv⟩
  have hn' : ¬ E.Adj t v := fun he => (s.second t (.inl rfl)).2.2 ⟨u,v,htu,he,huv⟩
  have he : ((E.drop w).drop t).Adj u v :=
    adj_drop.mpr ⟨adj_drop.mpr ⟨huv,huw,hvw⟩,hut,hvt⟩
  obtain ⟨ht,mt⟩ := s.center hv W x
  refine orient_ratio a (s.valid a.normal hv x) ht mt he
    (adj_drop.mpr ⟨htu,s.ne.symm,huw⟩) (fun h => hn' (adj_drop.mp h).1)
    ((deg_drop_far hv.simple hvw hn).trans dv) ?_ ?_
  · rw [after,if_neg hvw,if_neg hn,mv]
  simp only [after,huw,hwu,if_false,if_true,mu,deg_drop_adj hv.simple hwu,du]
  refine ⟨rfl,?_,?_⟩
  · apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_lt_pow.mp
    rw [zero_pow (by decide : (3 : ℕ) ≠ 0)]
    exact (outer_pos a.normal hx).trans_eq (a.cost_three x).symm
  · intro y
    rw [div_pow]
    exact congrArg₂ (· / ·) (a.twice x y) (a.cost_three x)

theorem Site.outside_ratio (a : Fees κ σ W μ η) (hv : Valid E m μ) (s : Site E m μ w t)
    (x : S) : HasRatio κ σ W μ η (E.drop w) (after E W μ m w x) t 6 (marginal W μ) := by
  obtain ⟨v,z,htv,hvz,hzt,hnv,hnz⟩ := s.path
  obtain ⟨dv,mv,_⟩ := s.second v (.inr (.inl htv))
  obtain ⟨dz,mz,_⟩ := s.second z (.inr (.inr ⟨v,htv,hvz⟩))
  have hvw : v ≠ w := fun e => s.apart (e ▸ htv.symm)
  have hzw : z ≠ w := fun e => hnv (e ▸ hvz.symm)
  have hvt := (htv.ne hv.simple).symm
  have hn : ¬ E.Adj t z := fun e => (s.second t (.inl rfl)).2.2 ⟨v,z,htv,e,hvz⟩
  have he : ((E.drop w).drop t).Adj v z :=
    adj_drop.mpr ⟨adj_drop.mpr ⟨hvz,hvw,hzw⟩,hvt,hzt⟩
  obtain ⟨ht,mt⟩ := s.center hv W x
  refine orient_ratio a (s.valid a.normal hv x) ht mt he
    (adj_drop.mpr ⟨htv,s.ne.symm,hvw⟩) (fun h => hn (adj_drop.mp h).1)
    ((deg_drop_far hv.simple hzw hnz).trans dz) ?_ ?_
  · rw [after,if_neg hzw,if_neg hnz,mz]
  simp only [after,hvw,hnv,if_false,mv,deg_drop_far hv.simple hvw hnv,dv]
  refine ⟨rfl,?_,?_⟩
  · have h₁ := a.normal.mass
    have hp := mul_nonneg (a.price.nn h₁ h₁ 3 3) (a.single.nn h₁ h₁ 3 3)
    apply lt_of_le_of_ne hp
    intro e
    exact a.pos.ne' (by rw [← a.cost_six, ← e, zero_pow (by decide : (6 : ℕ) ≠ 0)])
  · intro y
    rw [div_pow]
    exact congrArg₂ (· / ·) (a.once y) a.cost_six

end Cubic.Stability
