import Prophet58.ScoreWeight
import Prophet58.ScoreMoment
import Prophet58.ScoreInitial

/-! A uniform numerical constant for the price of a deletion. -/
namespace Prophet58.Score
noncomputable section
open Set Threshold
set_option maxHeartbeats 3000000

variable {k m : ℕ} {a K M N r : ℝ}

def Ready (M N r y P : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b*N*y ≤ P ∧ r*M ≤ 16*b^2*(M-1)

theorem dense (A : Maximizer k (m+1)) (hk : K=(k:ℝ)+1)
    (hm : M=(m:ℝ)+2) (hn : N=K+M) (hr : r=val (k+1) (k+m+3))
    (hd : N ≤ 3*K) :
    Ready M N r (A.f 1) (supply k (m+1) A.f) := by
  have u := mass_linear A
  rw [←hk] at u
  have y := (good A).pos
  have h : r ≤ 1 := by
    rw [hr,show k+m+3=k+(m+1)+2 by omega]
    exact (value_interval _ _).2.le
  have mp : 0 < M := by rw [hm];positivity
  have v := mul_le_mul_of_nonneg_right h mp.le
  by_cases b : 3 ≤ M
  · exact ⟨1/3,by norm_num,by linarith only [u,mul_le_mul_of_nonneg_right hd y.le],
      by linarith only [b,v]⟩
  have e : m=0 := by
    by_contra l
    have t : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith only [b,hm,t]
  have l : M = 2 := by rw [hm,e];norm_num
  cases k with
  | zero =>
    have q : r ≤ 83/100 := by rw [hr];exact first_small (by omega)
    refine ⟨1/3,by norm_num,by linarith only [u,mul_le_mul_of_nonneg_right hd y.le],?_⟩
    rw [l];linarith only [q]
  | succ k =>
    have w : N ≤ 2*K := by
      rw [hn,hk,l,Nat.cast_succ]
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
    exact ⟨1/2,by norm_num,by linarith only [u,mul_le_mul_of_nonneg_right w y.le],
      by linarith only [v,l]⟩

theorem exact_one {a : ℝ} (ha : a ∈ unit) (m : ℕ) :
    supply 0 (m+1) (tail a) = (1-a)^(0+m+3) := by
  have e := excess_identity 0 (m+1) a
  rw [capped_mass _ _ ha,show 0+(m+1)+2=0+m+3 by omega,one_tail] at e
  norm_num only [Nat.cast_zero] at e
  linarith only [e]

theorem low_one (A : Maximizer 0 (m+1)) (hm : M=(m:ℝ)+2) (hn : N=1+M)
    (h : N*a=1) (ha : 0 < a) (hs : 3*a < 1)
    (hr : r=val 1 (0+m+3)) (hj : 3 < 0+m+3) :
    Ready M N r (A.f 1) (supply 0 (m+1) A.f) := by
  have x : 3*a ∈ Ioc (0:ℝ) 1 := ⟨by positivity,hs.le⟩
  have p : 0 + (m:ℝ)+3=N := by linarith only [hm,hn]
  have e : N=(↑(0+m+3:ℕ):ℝ) := by push_cast;linarith only [p]
  have small := exact_one (Ioc_subset_Icc_self x) m
  have nn : N=(↑(0:ℕ):ℝ)+↑(m+1:ℕ)+2 := by push_cast;linarith only [p]
  have ht : N*(3*a) = 3*1 := by linarith only [h]
  have val_eq : r=val (0+1) (0+(m+1)+2) := by rw [show 0+(m+1)+2=0+m+3 by omega];exact hr
  by_cases hi : 6 ≤ 0+m+3
  · have v : r ≤ 4/5 := hr.trans_le (first_long hi)
    have t : 5 ≤ M := by
      have u : (6:ℝ) ≤ ↑(0+m+3:ℕ) := by exact_mod_cast hi
      linarith only [u,hn,e]
    have est : supply 0 (m+1) (tail (3*a)) ≤ 1/20 := by
      rw [small]
      exact exp_tail _ (by rw [← e,h]) hs.le
    refine ⟨1/4,by norm_num,?_,?_⟩
    · exact lower_sparse A x (by norm_num : (1:ℝ)=(↑(0:ℕ):ℝ)+1) nn ht val_eq
        est (c:=1/5) (by linarith only [v]) v (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · linarith only [t,mul_le_mul_of_nonneg_right v (show 0 ≤ M by linarith only [t])]
  · have v : r ≤ 83/100 := hr.trans_le (first_small (by omega))
    have t : 3 ≤ M := by
      have u : (4:ℝ) ≤ ↑(0+m+3:ℕ) := by exact_mod_cast (show 4 ≤ 0+m+3 by omega)
      linarith only [u,hn,e]
    have est : supply 0 (m+1) (tail (3*a)) ≤ 3/125 := by
      rw [small]
      have either : m=1 ∨ m=2 := by omega
      rcases either with e'|e' <;> subst m <;> norm_num at p ⊢
      · have z : a=1/4 := by rw [←p] at h;linarith only [h]
        rw [z];norm_num
      · have z : a=1/5 := by rw [←p] at h;linarith only [h]
        rw [z];norm_num
    refine ⟨7/25,by norm_num,?_,?_⟩
    · exact lower_sparse A x (by norm_num : (1:ℝ)=(↑(0:ℕ):ℝ)+1) nn ht val_eq
        est (c:=17/100) (by linarith only [v]) v (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · linarith only [t,mul_le_mul_of_nonneg_right v (show 0 ≤ M by linarith only [t])]

theorem sparse (A : Maximizer k (m+1)) (hk : K=(k:ℝ)+1)
    (hm : M=(m:ℝ)+2) (hn : N=K+M) (hr : r=val (k+1) (k+m+3))
    (hd : 3*K < N) :
    Ready M N r (A.f 1) (supply k (m+1) A.f) := by
  have kp : 0 < K := by rw [hk];positivity
  have np : 0 < N := by linarith only [kp,hd]
  have mp : 0 < M := by rw [hm];positivity
  have many : 3*(k+1) < k+m+3 := by
    have u : 3*((k:ℝ)+1) < (k:ℝ)+m+3 := by linarith only [hk,hm,hn,hd]
    exact_mod_cast u
  let a := K/N
  have ha : 0 < a := div_pos kp np
  have eq : N*a=K := mul_div_cancel₀ K np.ne'
  have hs : 3*a < 1 := by
    apply lt_of_mul_lt_mul_left _ np.le
    linarith only [eq,hd]
  have x : 3*a ∈ Ioc (0:ℝ) 1 := ⟨by positivity,hs.le⟩
  have ht : N*(3*a)=3*K := by linarith only [eq]
  have e : N=(k:ℝ)+m+3 := by linarith only [hn,hm,hk]
  have w : N*a=(k:ℝ)+1 := eq.trans hk
  have nn : N=(k:ℝ)+↑(m+1:ℕ)+2 := by push_cast;linarith only [e]
  have val_eq : r=val (k+1) (k+(m+1)+2) := by rw [show k+(m+1)+2=k+m+3 by omega];exact hr
  by_cases one : k=0
  · subst k
    have k1 : K=1 := by rw [hk];norm_num
    rw [k1] at hn eq
    exact low_one A hm hn eq ha hs hr (by omega)
  refine ⟨13/48,by norm_num,?_,?_⟩
  · by_cases two : k=1
    · have k2 : K=2 := by rw [hk,two];norm_num
      have v : r ≤ 179/200 := by rw [hr,two];exact two_small (by omega)
      have est := excess_two e w ha hs.le (by rw [eq,k2])
      exact lower_sparse A x hk nn ht val_eq est (c:=21/100)
        (by rw [k2];linarith only [v]) v (by norm_num) (by norm_num)
        (by rw [k2];norm_num) (by rw [k2];norm_num)
    · have hk' : 3 ≤ K := by
        rw [hk]
        exact_mod_cast (show 3 ≤ k+1 by omega)
      have v : r ≤ 1 := by rw [val_eq];exact (value_interval _ _).2.le
      have est := excess_three e w ha hs.le (by rw [eq];exact hk')
      have z := small_loss (by omega : 3 ≤ k+1) many
      rw [←hr,Nat.cast_succ,←hk] at z
      exact lower_sparse A x hk nn ht val_eq est z v (by norm_num) (by norm_num)
        (by linarith only [hk']) (by linarith only [hk'])
  · by_cases two : k=1
    · have v : r ≤ 179/200 := by rw [hr,two];exact two_small (by omega)
      have t : 5 ≤ M := by
        rw [hm];exact_mod_cast (show 5 ≤ m+2 by omega)
      linarith only [t,mul_le_mul_of_nonneg_right v mp.le]
    · have v : r ≤ 1 := by rw [val_eq];exact (value_interval _ _).2.le
      have t : 7 ≤ M := by
        rw [hm];exact_mod_cast (show 7 ≤ m+2 by omega)
      linarith only [t,mul_le_mul_of_nonneg_right v mp.le]

theorem ready (A : Maximizer k (m+1)) (hr : r=val (k+1) (k+m+3)) :
    Ready ((m:ℝ)+2) ((k:ℝ)+m+3) r (A.f 1) (supply k (m+1) A.f) := by
  have hn : (k:ℝ)+m+3 = ((k:ℝ)+1)+(m+2) := by ring
  rcases le_or_gt ((k:ℝ)+m+3) (3*((k:ℝ)+1)) with a|a
  · exact dense A rfl rfl hn hr a
  · exact sparse A rfl rfl hn hr a

end
end Prophet58.Score
