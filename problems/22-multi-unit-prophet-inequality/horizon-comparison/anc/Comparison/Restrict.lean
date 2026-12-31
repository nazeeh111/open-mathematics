import Comparison.Bound
import Comparison.Jump

/-! A family of bounds survives a reduction in the pass budget.
The state indexed by the pass position is held fixed. The corresponding
take position moves to the right, so the required jump cannot increase.
The price in unnormalized odds stays fixed as well. -/
namespace Prophet58.Support
noncomputable section
open Set Channel
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900

variable {k m l j b : ℕ} {h K M L μ ν z w x y : ℝ}
    {W : ℕ → ℝ → ℝ} {U V : ℝ → ℝ}

theorem feedback_exists (lo : 0 ≤ z) (hi : z ≤ (m:ℝ)+1) :
    ∃ v, 0 ≤ v ∧ v ≤ (m:ℝ)+2 ∧ feedback m v=z := by
  have c : Continuous (fun t : ℝ => ((m:ℝ)+1)*t^(m+2)) := by fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show z ∈ Icc (((m:ℝ)+1)*(0:ℝ)^(m+2)) (((m:ℝ)+1)*(1:ℝ)^(m+2)) by
      simpa using And.intro lo hi)
  refine ⟨takeMass m t,?_,?_,?_⟩
  · exact mul_nonneg (by positivity) (pow_nonneg ht.1 _)
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
  rw [feedback_at m ht.1]
  exact e

theorem prior (ml : m ≤ l) (wl : 0 ≤ w) (wu : w ≤ (m:ℝ)+2) :
    ∃ v, 0 ≤ v ∧ v ≤ (l:ℝ)+2 ∧ feedback l v = feedback m w ∧ v ≤ w := by
  obtain ⟨d,hd,a,e⟩ := Pair.chart m wl wu
  rcases hd.1.eq_or_lt with t|t
  · refine ⟨takeMass l 0,?_,?_,?_,?_⟩
    · simp [takeMass]
    · simp [takeMass]; positivity
    · rw [feedback_at l le_rfl,e,← t]
      simp [passMass]
    simpa [takeMass] using wl
  have zl : 0 ≤ feedback m w := e.symm ▸ mul_nonneg (by positivity) (pow_nonneg hd.1 _)
  have zu : feedback m w ≤ (l:ℝ)+1 := by
    rw [e]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.1 hd.2)).trans
      (add_le_add (Nat.cast_le.mpr ml) le_rfl)
  obtain ⟨v,vl,vu,f⟩ := feedback_exists zl zu
  refine ⟨v,vl,vu,f,le_of_mul_le_mul_left ?_ t⟩
  obtain ⟨c,hc,i,s⟩ := Pair.chart l vl vu
  have a1 : d*v ≤ d^(l+2)+feedback l v := by
    rw [s,i]
    have g := Affine.tangent (l+1) hc.1 hd.1
    rw [Nat.cast_succ] at g
    linarith only [g]
  have a2 : d*w = d^(m+2)+feedback m w := by
    rw [e,a,pow_succ d (m+1)]
    ring
  rw [a2,← f]
  exact a1.trans (add_le_add (pow_le_pow_of_le_one hd.1 hd.2 (by omega : m+2 ≤ l+2)) le_rfl)

theorem Test.change (h : Test K L μ j U V x z)
    (p : 0 < M) (q : 0 < L) (e : μ*(L/M)^j ≤ ν) :
    Test K M ν j U V x z := by
  obtain ⟨A,s,v,h⟩ := h
  refine ⟨A,s,v,fun t ht => ?_⟩
  have r := mul_le_mul_of_nonneg_left (h (L/M*t) (by positivity)) (div_pos p q).le
  apply le_trans _ (mul_le_mul_of_nonneg_right e (pow_nonneg ht (j+1)))
  convert r using 1
  · field_simp
    ring
  rw [mul_pow,pow_succ (L/M) j]
  field_simp
  ring

theorem Test.pass (t : Test K M μ j U V x z) (p : 0 < M) : U x ≤ V x := by
  obtain ⟨A,s,f,t⟩ := t
  have a := t 0 le_rfl
  have c := f x
  simp only [zero_mul,add_zero,zero_pow (by omega : j+1 ≠ 0),mul_zero] at a
  simp only [sub_self,zero_mul,add_zero] at c
  exact (sub_nonpos.mp (nonpos_of_mul_nonpos_right a p)).trans c

theorem Bound.center_step (t : Bound k l j h μ W) (hb : b < l+2) :
    W b 0 ≤ W (b+1) 0 := by
  have g : (b:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast (show b ≤ l+1 by omega)
  obtain ⟨v,vl,vu,e⟩ := feedback_exists (Nat.cast_nonneg _) g
  obtain ⟨z,_,p⟩ := t.check b hb v vl vu
  simpa only [pos,e,sub_self,mul_zero] using p.pass (by positivity)

theorem Bound.center (t : Bound k l j h μ W) (u : m ≤ l) :
    W (m+2) 0 ≤ W (l+2) 0 := by
  have r : ∀ i, m+2 ≤ i → i ≤ l+2 → W (m+2) 0 ≤ W i 0 := by
    intro i v
    induction i, v using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i _ ih =>
      intro q
      exact (ih (by omega)).trans (t.center_step (by omega))
  exact r (l+2) (by omega) le_rfl

theorem Bound.restrict (t : Bound k l j h μ W) (u : m ≤ l)
    (v : μ*(((l:ℝ)+2)/(m+2))^j ≤ ν) : Bound k m j h ν W := by
  have p := t.free
  refine ⟨t.scale,(show 0 ≤ μ*(((l:ℝ)+2)/(m+2))^j by positivity).trans v,
    t.nonneg,t.ends,t.shape,?_⟩
  intro b hb w wl wu
  obtain ⟨a,al,au,e,f⟩ := prior u wl wu
  obtain ⟨z,s,g⟩ := t.check b (by omega) a al au
  rw [e] at g s
  refine ⟨z,?_,g.change (by positivity) (by positivity) v⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left f _) t.scale.le).trans s

end
end Prophet58.Support
