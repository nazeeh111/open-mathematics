import Prophet58.Empirical
import Prophet58.Seed

/-!
Four observations and two choices. The same four cutoffs work for
every admissible law. The proof includes a uniform numerical margin.
-/
namespace Prophet58.FourFive
noncomputable section
open MeasureTheory Threshold IID
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The expected number of selections above a level exceeded with
probability x. Two possible histories lead to the last free decision. -/
def kept (x : ℝ) :=
  min (1/2) x + 1/2*min (3/20) x + 1/2*min (5/8) x +
    59/80*min (5/16) x + 1129/1280*x

def benchmark (x : ℝ) := 4*x-4*x^3+2*x^4

theorem four_count (x : ℝ) : Beta.capped x 4 2 = benchmark x := by
  norm_num [Beta.capped,benchmark]
  ring

theorem tangent (x t : ℝ) (hx : 0 ≤ x) (ux : x ≤ 1) (ht : 0 ≤ t) (ut : t ≤ 1) :
    benchmark x ≤ benchmark t+(x-t)*(4-12*t^2+8*t^3) := by
  rw [← sub_nonneg,show benchmark t+(x-t)*(4-12*t^2+8*t^3)-benchmark x =
    2*(x-t)^2*(x*(1-x)+x*(1-t)+t*(1-x)+3*t*(1-t)) by unfold benchmark; ring]
  have a := sub_nonneg.mpr ux
  have b := sub_nonneg.mpr ut
  positivity

/-- One tangent in each interval. Compared with the hand calculation,
the second, third and fifth tangents move slightly to certify 90.1%. -/
theorem layers (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1) :
    901/1000 * Beta.capped x 4 2 ≤ kept x := by
  rw [four_count,kept]
  have test (t : ℝ) (ht : 0 ≤ t) (ut : t ≤ 1) :=
    mul_le_mul_of_nonneg_left (tangent x t h u ht ut) (by norm_num : (0:ℝ) ≤ 901/1000)
  rcases le_total x (3/20) with e|e
  · rw [min_eq_right (by linarith : x ≤ 1/2),min_eq_right e,
        min_eq_right (by linarith : x ≤ 5/8),min_eq_right (by linarith : x ≤ 5/16)]
    refine (test 0 le_rfl (by norm_num)).trans ?_
    unfold benchmark
    linarith only [h]
  rw [min_eq_left e]
  rcases le_total x (5/16) with f|f
  · rw [min_eq_right (by linarith : x ≤ 1/2),min_eq_right f,
        min_eq_right (by linarith : x ≤ 5/8)]
    refine (test (3/13) (by norm_num) (by norm_num)).trans ?_
    unfold benchmark
    linarith only [e,f]
  rw [min_eq_left f]
  rcases le_total x (1/2) with g|g
  · rw [min_eq_right g,min_eq_right (by linarith : x ≤ 5/8)]
    refine (test (9/23) (by norm_num) (by norm_num)).trans ?_
    unfold benchmark
    linarith only [f,g]
  rw [min_eq_left g]
  rcases le_total x (5/8) with i|i
  · rw [min_eq_right i]
    refine (test (3/5) (by norm_num) (by norm_num)).trans ?_
    unfold benchmark
    linarith only [g,i]
  rw [min_eq_left i]
  refine (test (5/7) (by norm_num) (by norm_num)).trans ?_
  unfold benchmark
  linarith only [i,u]

theorem take (F : Law) (n k : ℕ) (q : ℝ) (h : 0 ≤ q) (u : q ≤ 1) :
    integrated F q + q*online F n k + (1-q)*online F n (k+1) ≤
      online F (n+1) (k+1) := by
  have a := row_value F n k h (sub_nonneg.mpr u)
  rw [show q+(1-q)=1 by ring,one_mul] at a
  simp only [layer,show q+(1-q)=1 by ring,mul_one] at a
  simpa only [integrated,portion,max_eq_left h] using a

/-- The four Bellman inequalities give the total reward of the rule
after the common continuation at (one slot, one rejection) is collected. -/
theorem policy (F : Law) :
    integrated F (1/2) + 1/2*integrated F (3/20) + 1/2*integrated F (5/8) +
      59/80*integrated F (5/16) + 1129/1280*mean F ≤ online F 4 2 := by
  have a := take F 3 1 (1/2) (by norm_num) (by norm_num)
  have b := take F 2 0 (3/20) (by norm_num) (by norm_num)
  have c := take F 2 1 (5/8) (by norm_num) (by norm_num)
  have d := take F 1 0 (5/16) (by norm_num) (by norm_num)
  rw [show online F 2 0 = 0 by rfl] at b
  rw [online_full F 2 2 le_rfl] at c
  rw [show online F 1 0 = 0 by rfl,online_full F 1 1 le_rfl] at d
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at c d
  linarith only [a,b,c,d]

theorem guarantee (F : Law) : 901/1000 * prophet F 4 2 ≤ online F 4 2 := by
  have a := part_int F (1/2)
  have b := (part_int F (3/20)).const_mul (1/2)
  have c := (part_int F (5/8)).const_mul (1/2)
  have d := (part_int F (5/16)).const_mul (59/80)
  have f := (freq_int F).const_mul (1129/1280)
  have ab : Integrable (fun t => portion F (1/2) t+1/2*portion F (3/20) t) heights :=
    a.add b
  have abc : Integrable (fun t => portion F (1/2) t+1/2*portion F (3/20) t+
      1/2*portion F (5/8) t) heights := ab.add c
  have abcd : Integrable (fun t => portion F (1/2) t+1/2*portion F (3/20) t+
      1/2*portion F (5/8) t+59/80*portion F (5/16) t) heights := abc.add d
  apply le_trans _ (policy F)
  rw [prophet,← integral_const_mul,integrated,integrated,integrated,integrated,
    ← freq_mean,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add a b,← integral_add ab c,
    ← integral_add abc d,← integral_add abcd f]
  apply integral_mono ((prophet_integrable F 4 2).const_mul (901/1000))
    (abcd.add f)
  intro t
  simp only [portion,max_eq_left (by norm_num : (0:ℝ) ≤ 1/2),
    max_eq_left (by norm_num : (0:ℝ) ≤ 3/20),max_eq_left (by norm_num : (0:ℝ) ≤ 5/8),
    max_eq_left (by norm_num : (0:ℝ) ≤ 5/16)]
  exact layers _ (freq_range F t).1 (freq_range F t).2

theorem four : 901/1000 ≤ ratioInf 2 4 := by
  rw [original (by decide : 2 ≤ 4)]
  apply val_lower
  intro F
  rw [le_div_iff₀ (F.positive.trans_le (prophet_min F 3 1))]
  exact guarantee F

end
end Prophet58.FourFive
