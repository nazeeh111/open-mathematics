import Prophet58.Limit

/-! A discrete primitive for the full scale of the drop, with improved
dependence near the diagonal. This comparison is independent of
the probabilistic estimate. -/
namespace Prophet58.Bulk
noncomputable section
open Real Filter Topology

def endRate (k n : ℕ) := √(((n:ℝ)+1-k)/((n:ℝ)+1))
def bonus (k n : ℕ) := 2*√(k:ℝ)/(200*(n:ℝ)*(1+endRate k n))

variable {k n : ℕ}

theorem end_square (hn : k ≤ n) :
    endRate k n ^ 2 = ((n:ℝ)+1-k)/((n:ℝ)+1) := by
  have b : (k:ℝ) ≤ n := Nat.cast_le.mpr hn
  exact sq_sqrt (div_nonneg (by linarith) (by positivity))

theorem end_pos (hn : k ≤ n) : 0 < endRate k n := by
  have b : (k:ℝ) ≤ n := Nat.cast_le.mpr hn
  exact sqrt_pos.mpr (div_pos (by linarith) (by positivity))

theorem end_step (hn : k ≤ n) :
    endRate k n ≤ endRate k (n+1) ∧
    (endRate k (n+1)^2-endRate k n^2)*((n:ℝ)+2)=1-endRate k n^2 := by
  have v := end_square hn
  have w := end_square (hn.trans (Nat.le_succ n))
  rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring] at w
  constructor
  · apply le_of_sq_le_sq _ (end_pos (hn.trans (Nat.le_succ n))).le
    rw [v,w,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  rw [v,w]
  field_simp
  ring

theorem bound {x y t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hxy : x ≤ y) (eq : (y^2-x^2)*(t+2)=1-x^2) :
    2/(t*(1+x))-2/((t+1)*(1+y)) ≤ 1/(t*(t+1)*x) := by
  have hy := hx.trans_le hxy
  have b := sub_nonneg.mpr hxy
  have a : 2*t*x*(y-x) ≤ (y^2-x^2)*(t+2) := by
    have v := mul_nonneg ht.le (sq_nonneg (y-x))
    linarith only [v, mul_nonneg b (add_nonneg hy.le hx.le)]
  have c : 0 ≤ 1-x := by
    have v : 0 ≤ 1-x^2 := by
      rw [← eq]
      apply mul_nonneg _ (by positivity)
      rw [sq_sub_sq]
      exact mul_nonneg (by positivity) b
    linarith only [v,sq_nonneg (x-1)]
  rw [div_sub_div 2 2 (by positivity : t*(1+x) ≠ 0)
    (by positivity : (t+1)*(1+y) ≠ 0),div_le_div_iff₀ (by positivity) (by positivity)]
  have z : 2*t*x*(y-x) ≤ (1-x)*(1+y) := by
    linarith only [a,eq,mul_nonneg b c]
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ t*(t+1))]

theorem increment_bound (hk : 0 < k) (hn : k ≤ n) :
    bonus k n - bonus k (n+1) ≤ 5*requested k n := by
  have g := end_step hn
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hn)
  have w := bound (end_pos hn) p g.1 g.2
  have r : √((k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+1-k))) =
      √(k:ℝ)/(((n:ℝ)+1)*endRate k n) := by
    rw [Real.sqrt_div (by positivity),
      show ((n:ℝ)+1)*((n:ℝ)+1-k)=(((n:ℝ)+1)*endRate k n)^2 by
        rw [mul_pow,end_square hn]
        field_simp; ring,
      sqrt_sq (mul_nonneg (by positivity) (end_pos hn).le)]
  have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ √(k:ℝ)/200)
  unfold bonus requested
  rw [r,Nat.cast_succ]
  have x := end_pos hn
  have y := end_pos (hn.trans (Nat.le_succ n))
  convert e using 1 <;> field_simp <;> ring

theorem bonus_range (hk : 0 < k) (hn : k ≤ n) :
    0 < bonus k n ∧ bonus k n ≤ (√(k:ℝ)/100)/n := by
  have p := end_pos hn
  have z : 0 < n := hk.trans_le hn
  unfold bonus
  refine ⟨by positivity,?_⟩
  refine le_trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ) < 200*n) (le_mul_of_one_le_right
      (by positivity) (le_add_of_nonneg_right p.le))) ?_
  exact le_of_eq (by ring)

theorem improved (hk : 0 < k) (hn : k ≤ n)
    (step : ∀ j, n ≤ j → 5*requested k j < val k j - val k (j+1)) :
    let L := ⨅ i : ℕ, val k (n+i)
    StrictAnti (fun i : ℕ => val k (n+i)) ∧
    Tendsto (val k) atTop (𝓝 L) ∧ L + bonus k n < val k n := by
  let f := fun i : ℕ => val k (n+i)
  have h : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have a := Nat.le_add_right n i
    have b := requested_pos hk (hn.trans a)
    exact sub_pos.mp ((by positivity : 0 < 5*requested k (n+i)).trans (step _ a))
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
  have e : StrictAnti (fun i : ℕ => f i - bonus k (n+i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have z := (increment_bound hk (hn.trans (Nat.le_add_right _ _))).trans_lt
      (step (n+i) (by omega))
    simp only [f,← Nat.add_assoc]
    linarith only [z]
  have q : Tendsto (fun i : ℕ => ((n+i:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    exact Nat.cast_le.mpr (Nat.le_add_left i n)
  have g : Tendsto (fun i : ℕ => bonus k (n+i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (bonus_range hk (hn.trans (Nat.le_add_right _ _))).1.le)
      (fun i => (bonus_range hk (hn.trans (Nat.le_add_right _ _))).2)
      (tendsto_const_nhds.div_atTop q)
  have u := le_of_tendsto (hf.sub g)
    ((eventually_ge_atTop 1).mono fun _ hi => e.antitone hi)
  have v := u.trans_lt (e (show 0 < 1 by decide))
  simp only [f,Nat.add_zero,sub_zero] at v
  exact lt_sub_iff_add_lt.mp v

end
end Prophet58.Bulk
