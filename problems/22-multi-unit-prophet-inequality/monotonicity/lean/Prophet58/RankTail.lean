import Prophet58.RankMass

/-! Convert squared deviations on old ranks into a bound for total
variation. Terminal ranks are estimated together by their total mass. -/
namespace Prophet58.Rank
noncomputable section
open Finset

def target (M b y E h : ℝ) :=
  |y-b|+(E+b-2*(M-y+b)+M+M*h^2)/(2*h)

variable {M b : ℕ} {v u : Vec} {y h : ℝ}

theorem linear_abs (x h : ℝ) :
    2*h*|x| ≤ x^2+h^2 := by
  nlinarith only [sq_abs x,sq_nonneg (|x|-h)]

theorem distance_split (hb : b ≤ M) (u : Vec) :
    distance M u = distance b u + ∑ i ∈ Ico b M, |u i-1| :=
  (sum_range_add_sum_Ico (fun i => |u i-1|) hb).symm

theorem State.tail (s : State M b y v) (hh : 0 < h) :
    (∑ i ∈ Ico b M, |v i-1|) ≤
      (energy M v+b-2*(M-y+b)+M+M*h^2)/(2*h) := by
  have tb := s.size
  have sq : ∑ i ∈ Ico b M, (v i)^2 = energy M v := by
    have e := sum_range_add_sum_Ico (fun i => (v i)^2) tb
    have z : ∑ i ∈ range b, (v i)^2 = 0 :=
      sum_eq_zero fun i hi => by rw [s.initial i (mem_range.mp hi)];norm_num
    rwa [z,zero_add] at e
  have wt : ∑ i ∈ Ico b M, v i = M-y := s.prior_eq
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
  calc
    _ ≤ ∑ i ∈ Ico b M, ((v i)^2-2*v i+1+h^2) := by
      refine sum_le_sum (fun i _ => ?_)
      linarith only [linear_abs (v i-1) h]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sq,← mul_sum,wt,
        sum_const,sum_const,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub tb]
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg h)]

theorem base (s : State M b y v) (hh : 0 < h)
    (first : distance b u ≤ |y-b|) (last : ∀ i, b ≤ i → u i=v i) :
    distance M u ≤ target M b y (energy M v) h := by
  rw [distance_split s.size,target]
  apply add_le_add first
  refine le_trans ?_ (s.tail hh)
  exact sum_le_sum (fun i hi => by rw [last i (mem_Ico.mp hi).1])

theorem settle_full (s : State M b y v) (hy : 0 ≤ y) (hh : 0 < h) (hm : 2 ≤ M) :
    distance M (finish b y v) ≤ target M b y (energy M v) h := by
  by_cases e : b=0
  · subst b
    have t : distance M (put 0 y v) ≤ distance M v + y := by
      calc
        _ ≤ ∑ i ∈ range M, (|v i-1|+ if i=0 then y else 0) := by
          apply sum_le_sum
          intro i _
          by_cases z : i=0
          · rw [put,if_pos z,show v i+y-1=v i-1+y by ring]
            simpa [abs_of_nonneg hy] using abs_add_le (v i-1) y
          simp [put,z]
        _ = _ := by rw [sum_add_distrib,spike (by omega : 0 < M)];rfl
    have d := s.tail hh
    rw [Nat.Ico_zero_eq_range] at d
    rw [finish,if_pos rfl,target,Nat.cast_zero,sub_zero,abs_of_nonneg hy]
    refine t.trans ?_
    unfold distance
    simpa only [Nat.cast_zero,add_comm] using add_le_add_right d y
  have hb : 0 < b := by omega
  rw [finish,if_neg e]
  apply base s hh
  · have z : 0 < (b:ℝ) := by exact_mod_cast hb
    calc
      _ = ∑ _i ∈ range b, |y/b-1| := by
        exact sum_congr rfl (fun i hi => by simp [pad,s.initial i (mem_range.mp hi),mem_range.mp hi])
      _ = |y-(b:ℝ)| := by
        rw [sum_const,card_range,nsmul_eq_mul]
        nth_rw 1 [← abs_of_pos z]
        rw [← abs_mul,mul_sub,mul_div_cancel₀ _ z.ne',mul_one]
      _ ≤ |y-(b:ℝ)| := le_rfl
  exact fun i hi => by simp [pad,not_lt.mpr hi]

theorem settle_clip (s : State M (b+1) y v) (hy : y ≤ 1) (hh : 0 < h) :
    distance M (put b y v) ≤ target M (b+1) y (energy M v) h := by
  rw [← Nat.cast_succ]
  apply base s hh
  · have neg : y-((b:ℝ)+1) ≤ 0 := by linarith only [hy,Nat.cast_nonneg (α:=ℝ) b]
    unfold distance
    rw [sum_range_succ, Nat.cast_succ, abs_of_nonpos neg]
    have z : ∑ i ∈ range b, |put b y v i-1| = (b:ℝ) := by
      trans ∑ _i ∈ range b, (1:ℝ)
      · refine sum_congr rfl (fun i hi => ?_)
        have t := mem_range.mp hi
        simp [put,t.ne,s.initial i (by omega)]
      simp
    rw [z,put,if_pos rfl,s.initial b (by omega),zero_add,abs_of_nonpos (sub_nonpos.mpr hy)]
    exact le_of_eq (by ring)
  intro i hi
  simp [put,show i ≠ b by omega]

end
end Prophet58.Rank
