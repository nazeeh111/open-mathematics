import Prophet58.MomentBound
import Prophet58.MomentDomain
import Prophet58.Selections
import Prophet58.Seed

/-! The stopped estimate controls the loss of the sharp infimum.
The table test concerns only two real parameters. -/
namespace Prophet58.Moment
noncomputable section
open Real

variable {k m : ℕ} {a h d e : ℝ}

theorem loss (grid : Jet.cover 8 0 0 2 = true)
    (C : Calibration k m) (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (hh : 0 < h) (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ))
    (ha : a=rate k m) (hd : d=a*h) (he : e=(1-a)*h) :
    target d e < h*deficit C.t := by
  have kp : 0 < (k+1:ℝ) := by positivity
  have mp : 0 < (m+2:ℝ) := by positivity
  have ka : a=(k+1:ℝ)/((k+1:ℝ)+(m+2:ℝ)) := by
    rw [show (k+1:ℝ)+(m+2:ℝ)=k+m+3 by ring]
    exact ha
  obtain ⟨_,u,v,w⟩ := Bulk.unit_eq kp mp ka hs
  rw [← hd,← he] at u
  rw [← hd] at v
  rw [← he] at w
  have hl : 0 ≤ d := by rw [hd,ha];exact mul_nonneg (rate_bounds k m).1.le hh.le
  have hu : 0 ≤ e := by
    rw [he,ha];exact mul_nonneg (sub_nonneg.mpr (rate_bounds k m).2.le) hh.le
  have sum : d+e=h := by rw [hd,he]; ring
  have p : (4:ℝ) ≤ k+1 := by exact_mod_cast hk
  have q : (4:ℝ) ≤ m+2 := by exact_mod_cast hm
  have ⟨dl,eu⟩ := ranges p q hl hu sum v w
  have dx : d*(d+e) ≤ 1/4 := by
    rw [sum]
    linarith only [v,mul_le_mul_of_nonneg_right q (mul_nonneg hl hh.le)]
  have ex : e*(d+e) ≤ 1/4 := by
    rw [sum]
    linarith only [w,mul_le_mul_of_nonneg_right p (mul_nonneg hu hh.le)]
  have ok := Jet.domain grid hl hu dl eu dx ex
  obtain ⟨cp,ct,_,_⟩ := limits hl hu dl eu
  let H := 1/2-correction d e
  let c := target d e
  have kb : 1/(k+1:ℝ)=e*h := by symm; rw [eq_div_iff kp.ne']; linarith only [w]
  have a0 : info k m ≤ H := by
    rw [show H=Beta.ceiling (k+1) (m+2) by
      unfold H
      rw [adjust_eq kp mp sum u v w]
      unfold adjust Beta.ceiling
      ring]
    exact Beta.fourth _ _
  have ord : c/h/(k+1:ℝ) ≤ 1 := by
    have f : c/h/(k+1:ℝ)=c*e := by
      rw [← mul_one_div _ (k+1:ℝ),kb]
      field_simp
      ring
    rw [f]
    exact mul_le_one₀ ct hu (by linarith only [eu])
  have pos : 0 < h*tiltL d e+h*tiltR d e-H/(k+1:ℝ) := by
    rw [← mul_one_div H,kb]
    have f := mul_pos hh (signs hl hu dl eu).1
    unfold H
    linarith only [f]
  have g := moment hk hm hh hs ha hd he ok
  rw [ha] at g
  have t : -correction d e-number d e =
      -H-(h*tiltL d e+h*tiltR d e-H/(k+1:ℝ))*(c/h) := by
    rw [← mul_one_div H,kb,number]
    unfold H c
    field_simp
    ring
  rw [t] at g
  have u0 := deficit_test C.allocated C.valid C.fit C.pool a0 ord pos g
  rw [C.exact_deficit,mul_comm]
  exact (div_lt_iff₀ hh).mp u0

def estimate (K M : ℝ) :=
  let D := √(K*M/(K+M))
  D*target (D/M) (D/K)

theorem estimate_bound (grid : Jet.cover 8 0 0 2 = true)
    (hk : 4 ≤ k+1) (hm : 4 ≤ m+2) (C : Calibration k m) :
    estimate (k+1) (m+2) < deficit C.t := by
  let K : ℝ := k+1
  let M : ℝ := m+2
  let D := √(K*M/(K+M))
  have kp : 0 < K := by unfold K;positivity
  have mp : 0 < M := by unfold M;positivity
  have dp : 0 < D := by unfold D; positivity
  have sq : D^2=K*M/(K+M) := sq_sqrt (by positivity)
  have ss : K*M*(1/D)^2=K+M := by
    rw [div_pow,sq];field_simp
  have a : rate k m=K/(K+M) := by
    unfold K M
    rw [show (k:ℝ)+1+(m+2)=k+m+3 by ring];rfl
  have b : 1-rate k m=M/(K+M) := by rw [a];field_simp
  have l : D/M=rate k m*(1/D) := by
    rw [a]
    field_simp
    linarith only [(eq_div_iff (by positivity)).mp sq]
  have r : D/K=(1-rate k m)*(1/D) := by
    rw [b]
    field_simp
    linarith only [(eq_div_iff (by positivity)).mp sq]
  have f := loss grid C hk hm (by positivity : 0 < 1/D) ss rfl l r
  change D*target (D/M) (D/K) < _
  rw [mul_comm,← lt_div_iff₀ dp]
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using f

theorem original_loss (grid : Jet.cover 8 0 0 2 = true)
    {K N : ℕ} (hk : 4 ≤ K) (hn : K+4 ≤ N) :
    estimate K ((N:ℝ)-K) < K*(1-IID.ratioInf K N) := by
  obtain ⟨i,rfl⟩ : ∃ i, K=i+1 := ⟨K-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, N=i+j+3 := ⟨N-(i+3),by omega⟩
  obtain ⟨C⟩ := calibration i j
  have l := estimate_bound grid hk (by omega : 4 ≤ j+2) C
  rw [C.exact_deficit] at l
  rw [IID.original (by omega)]
  push_cast
  rw [show (i:ℝ)+j+3-(i+1)=j+2 by ring]
  exact l

end
end Prophet58.Moment
