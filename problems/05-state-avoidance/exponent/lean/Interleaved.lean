import Weighted

namespace Avoidance

/-- The rank of a mass m when a counted step originates at a multiple of c. -/
def rounded (D s c K m : Nat) : Nat :=
  budget D s (min D (K/c)) (m/c)

private theorem rounded_le {D s c K : Nat} (m : Nat) :
    rounded D s c K m ≤ 6*s := by
  unfold rounded budget
  have := score_le D s (m/c)
  omega

private theorem rounded_mono {D s c K m j : Nat}
    (ps : 0 < s) (pc : 0 < c) (le : j ≤ m) :
    rounded D s c K j ≤ rounded D s c K m := by
  have lj : j/c ≤ m/c := (Nat.le_div_iff_mul_le pc).mpr (by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_div_le j c) le)
  have a := score_mono (m:=D) ps lj
  have b := score_mono (m:=D) ps
    (Nat.sub_le_sub_left lj (min D (K/c)))
  unfold rounded budget
  omega

/-- Intervening steps need not preserve the count of predecessors or
    divisibility by c. Only the step's starting mass is required to be c*t. -/
theorem rounded_strict {D s c K m j t : Nat}
    (ps : 0 < s) (sq : D ≤ s*s) (pc : 0 < c)
    (pure : m = c*t) (td : t ≤ D) (mk : m < K) (jm : j < m)
    (gain : (D+t)*(K-m) ≤ D*(K-j)) :
    rounded D s c K j < rounded D s c K m := by
  let h := min D (K/c)
  have hm : h ≤ D := Nat.min_le_left _ _
  have hc : c*h ≤ K := Nat.le_trans (Nat.mul_le_mul_left c (Nat.min_le_right _ _))
    (Nat.mul_div_le ..)
  have th : t ≤ h := Nat.le_min.mpr ⟨td,(Nat.le_div_iff_mul_le pc).mpr
    (by rw [Nat.mul_comm]; omega)⟩
  have mt : m/c = t := by rw [pure, Nat.mul_div_cancel_left _ pc]
  have lt : j/c < t := (Nat.div_lt_iff_lt_mul pc).mpr (by rw [Nat.mul_comm]; omega)
  unfold rounded
  rw [mt]
  by_cases equal : t = h
  · have a := score_mono (m:=D) ps (Nat.le_of_lt lt)
    have b : score D s (h-t) < score D s (h-j/c) := by
      apply score_strict ps sq (by omega) (Nat.le_trans (Nat.sub_le _ _) hm)
      rw [show h-t = 0 by omega]
      simp
    have hx := score_le D s (h-j/c)
    have hy := score_le D s (h-t)
    change budget D s h (j/c) < budget D s h t
    unfold budget
    omega
  apply budget_lt ps sq hm (show t < h by omega) lt
  have g : t*(K-m) ≤ D*(m-j) := by
    rw [Nat.add_mul] at gain
    rw [show K-j = (K-m)+(m-j) by omega, Nat.mul_add] at gain
    omega
  have u : c*(h-t) ≤ K-m := by rw [Nat.mul_sub]; omega
  have v : m-j ≤ c*(t-j/c) := by
    have := Nat.mul_div_le j c
    rw [Nat.mul_sub]
    omega
  apply Nat.le_of_mul_le_mul_left _ pc
  rw [Nat.mul_left_comm c t, Nat.mul_left_comm c D]
  exact Nat.le_trans (Nat.mul_le_mul_left t u) (Nat.le_trans g (Nat.mul_le_mul_left D v))

namespace Law
variable {S A : Type} [DecidableEq S]
variable {δ : S → A → S} {W R : List S} {q : S} {p : List A}
variable {B : List (List A)} {L D : Nat}

/-- R may repeat the states on the exceptional cycles often enough to
    guarantee h hits whenever any of them is a predecessor. Without these
    states the mass of each surviving input is c. -/
theorem mixed_budget (F : Law δ W R q p B L D)
    (h a s c : Nat) (ps : 0 < s) (sq : D ≤ s*s) (pc : 0 < c)
    (small : ∀ v, 0 < pre δ W q v → pre δ W q v < pre δ W q [] →
      pre δ R q v < h → pre δ W q v = c * pre δ R q v)
    (cap : pre δ W q [] * D^(a+1) < (D+h)^(a+1)) :
    ∃ w : List A, w.length ≤ p.length + (1+a+6*s)*L ∧ ∀ x, run δ x w ≠ q := by
  let M := pre δ W q
  let K := M []
  let bgt := rounded D s c K
  have endgame : ∀ m (v : List A), M v = m → m < K → ∀ b : Nat,
      K * D^(b+1) < (D+h)^(b+1)*(K-m) →
      ∃ z : List A, z.length ≤ v.length + (b+bgt m)*L ∧ M z = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v eq lt b bound
      by_cases e : m = 0
      · exact ⟨v,by omega,eq.trans e⟩
      have pos : 0 < M v := by omega
      have lessK : M v < K := by omega
      obtain ⟨u,hu,less,mult⟩ := F.drift v pos lessK
      let j := M (u++v)
      have step : j < m := Nat.lt_of_lt_of_eq less eq
      have next : j < K := by omega
      have len := F.cost u hu
      obtain ⟨b',cap',decrease⟩ : ∃ b' : Nat,
          K*D^(b'+1) < (D+h)^(b'+1)*(K-j) ∧ b'+bgt j < b+bgt m := by
        by_cases big : h ≤ pre δ R q v
        · have jump : (D+h)*(K-m) ≤ D*(K-j) := by
            rw [← eq]
            exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) big)) mult
          have main := Nat.lt_of_lt_of_le bound (by
            rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left ((D+h)^b) jump)
          rw [Nat.pow_succ, ← Nat.mul_assoc K, Nat.mul_left_comm ((D+h)^b) D,
            Nat.mul_comm D, Nat.mul_assoc] at main
          have reduced : K*D^b < (D+h)^b*(K-j) := by
            apply Nat.lt_of_not_ge
            intro no
            have z := Nat.mul_le_mul_right D no
            rw [Nat.mul_assoc K] at z
            omega
          have mono : bgt j ≤ bgt m := rounded_mono ps pc (Nat.le_of_lt step)
          cases b with
          | zero => simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at reduced; omega
          | succ b => exact ⟨b,reduced,by omega⟩
        · have pure : m = c * pre δ R q v := eq.symm.trans (small _ pos lessK (by omega))
          have td : pre δ R q v ≤ D := by
            have upper : count B (fun t => test (run δ q (t++v)) q) ≤ count B (fun _ => 1) := by
              apply count_le
              intro z _
              unfold test
              split <;> omega
            rw [count_const,Nat.mul_one] at upper
            have z := Nat.le_trans (F.spread v) (Nat.mul_le_mul_left D upper)
            rw [Nat.mul_comm D] at z
            exact Nat.le_of_mul_le_mul_left z F.size
          have strict : bgt j < bgt m := rounded_strict ps sq pc pure td lt step
            (by rw [← eq]; exact mult)
          exact ⟨b,Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_left _ (by omega)),by omega⟩
      obtain ⟨z,lz,mz⟩ := ih j step (u++v) rfl next b' cap'
      have le := Nat.mul_le_mul_right L decrease
      rw [Nat.succ_mul] at le
      rw [List.length_append] at lz
      exact ⟨z,by omega,mz⟩
  obtain ⟨v,lv,hv⟩ := F.start
  have hK : M v < K := hv
  obtain ⟨z,lz,mz⟩ := endgame (M v) v rfl hK a
    (Nat.lt_of_lt_of_le cap (by
      have z := Nat.mul_le_mul_left ((D+h)^(a+1)) (show 1 ≤ K - M v by omega)
      rw [Nat.mul_one] at z
      exact z))
  refine ⟨p++z,?_,fun x => ?_⟩
  · have bc : bgt (M v) ≤ 6*s := rounded_le _
    have zz := Nat.mul_le_mul_right L (Nat.add_le_add_left bc a)
    rw [List.length_append,Nat.add_assoc 1,Nat.add_mul,Nat.one_mul]
    omega
  · rw [run_app]; exact (pre_zero ..).mp mz _ (F.cover x)

end Law
end Avoidance
