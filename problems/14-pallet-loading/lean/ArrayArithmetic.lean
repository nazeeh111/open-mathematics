import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Divisibility in the two residue products. -/
namespace PalletLoading.Lines
variable {R T a b A B e K : ℕ}

private theorem minusDvd {m x y : ℤ} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x-y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u-v,by rw [hu,hv,mul_sub]⟩

private theorem both_dvd {z m : ℕ} (co : R.Coprime T) (hr : m ∣ R*z) (ht : m ∣ T*z) :
    m ∣ z := by
  have h := Nat.dvd_gcd hr ht
  rw [Nat.gcd_mul_right, co.gcd_eq_one, one_mul] at h
  exact h

theorem band (co : R.Coprime T) (tp : 0<T)
    (eq : T*(a*A)=R*(b*B)+T*(R*e))
    (ha : (a:ℤ) ∣ ((a:ℤ)*A + (b:ℤ)*B) + (T:ℤ)*e)
    (hb : (b:ℤ) ∣ ((a:ℤ)*A + (b:ℤ)*B) - (R:ℤ)*e) :
    ∃ M C : ℕ, a*A=R*(M*a) ∧ b*B=T*(C*b) ∧ M*a=C*b+e := by
  have td : T ∣ R*(b*B) := by
    have h : T ∣ R*(b*B)+T*(R*e) := eq ▸ dvd_mul_right T (a*A)
    exact (Nat.dvd_add_iff_left (dvd_mul_right T (R*e))).mpr h
  obtain ⟨c,hc⟩ := co.symm.dvd_of_dvd_mul_left td
  have hu : a*A=R*(c+e) := by
    apply Nat.mul_left_cancel tp
    rw [eq,hc]
    ring
  have ma : a ∣ c+e := by
    apply both_dvd co
    · rw [←hu]
      exact dvd_mul_right _ _
    · have h := minusDvd ha (dvd_mul_right (a:ℤ) (A:ℤ))
      have h₀ : (b:ℤ)*B=(T:ℤ)*c := by exact_mod_cast hc
      rw [h₀, show (a:ℤ)*A+↑T*↑c+↑T*↑e-↑a*↑A = ↑T*(↑c+↑e) by ring] at h
      exact_mod_cast h
  have cb : b ∣ c := by
    apply both_dvd co
    · have h := minusDvd hb (dvd_mul_right (b:ℤ) (B:ℤ))
      have h₀ : (a:ℤ)*A=(R:ℤ)*(c+e) := by exact_mod_cast hu
      rw [h₀,show (R:ℤ)*(c+e)+↑b*↑B-↑R*↑e-↑b*↑B=↑R*↑c by ring] at h
      exact_mod_cast h
    · rw [←hc]
      exact dvd_mul_right _ _
  obtain ⟨M,hM⟩ := ma
  obtain ⟨C,hC⟩ := cb
  refine ⟨M,C,?_,?_,?_⟩
  · rw [hu,hM,Nat.mul_comm M]
  · rw [hc,hC,Nat.mul_comm C]
  · rw [Nat.mul_comm M,←hM,hC,Nat.mul_comm C]

/-- If both factors have positive sign, each term alone uses the whole
waste budget. -/
private theorem pos_bound {r s U : ℤ} (ka : s < a)
    (rp : 0 < r) (e : r*s=K) (up : 0 ≤ U) (hd : (a:ℤ) ∣ U-s) :
    (K:ℤ) ≤ r*U := by
  obtain ⟨z,hz⟩ := hd
  have su : s ≤ U := by
    by_cases h : 0 ≤ z
    · have := mul_nonneg (Int.ofNat_nonneg a) h
      omega
    · have := mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (Int.ofNat_nonneg a)
      rw [mul_neg_one] at this
      omega
  rw [← e]
  exact mul_le_mul_of_nonneg_left su rp.le

theorem signs_of_lt {r s u v : ℤ} (kp : 0 < K) (ka : s<a) (kb : v<b)
    (e₁ : r*s=K) (e₂ : u*v=K)
    (h : r*(↑b*↑B)+u*(↑a*↑A)=K)
    (da : (a:ℤ) ∣ (↑a*↑A+↑b*↑B)-s) (db : (b:ℤ) ∣ (↑a*↑A+↑b*↑B)-v) :
    (r<0 ∧ s<0 ∧ 0<u ∧ 0<v) ∨ (u<0 ∧ v<0 ∧ 0<r ∧ 0<s) := by
  have ha := mul_nonneg (Int.ofNat_nonneg a) (Int.ofNat_nonneg A)
  have hb := mul_nonneg (Int.ofNat_nonneg b) (Int.ofNat_nonneg B)
  have kpos : (0:ℤ) < K := by omega
  rcases (mul_pos_iff.mp (e₁.symm ▸ kpos : 0 < r*s)) with hrs|hrs <;>
    rcases (mul_pos_iff.mp (e₂.symm ▸ kpos : 0 < u*v)) with huv|huv
  · have d₁ := minusDvd da (dvd_mul_right (a:ℤ) (A:ℤ))
    have d₂ := minusDvd db (dvd_mul_right (b:ℤ) (B:ℤ))
    rw [show (a:ℤ)*A+↑b*↑B-s-↑a*↑A=↑b*↑B-s by ring] at d₁
    rw [show (a:ℤ)*A+↑b*↑B-v-↑b*↑B=↑a*↑A-v by ring] at d₂
    have pa := pos_bound ka hrs.1 e₁ hb d₁
    have pb := pos_bound kb huv.1 e₂ ha d₂
    omega
  · omega
  · omega
  · have x := mul_nonpos_of_nonpos_of_nonneg hrs.1.le hb
    have y := mul_nonpos_of_nonpos_of_nonneg huv.1.le ha
    omega

theorem signs {r s u v : ℤ} (kp : 0 < K) (ka : K<a) (kb : K<b)
    (e₁ : r*s=K) (e₂ : u*v=K)
    (h : r*(↑b*↑B)+u*(↑a*↑A)=K)
    (da : (a:ℤ) ∣ (↑a*↑A+↑b*↑B)-s) (db : (b:ℤ) ∣ (↑a*↑A+↑b*↑B)-v) :
    (r<0 ∧ s<0 ∧ 0<u ∧ 0<v) ∨ (u<0 ∧ v<0 ∧ 0<r ∧ 0<s) := by
  have bound {r s : ℤ} (he : r*s=K) : s ≤ K := by
    by_cases hs : 0 < s
    · have hr : 0 < r := by
        by_contra h
        have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hs.le
        omega
      have := mul_le_mul_of_nonneg_right (show (1:ℤ)≤r by omega) hs.le
      rw [one_mul] at this
      omega
    · omega
  exact signs_of_lt kp (lt_of_le_of_lt (bound e₁) (by omega))
    (lt_of_le_of_lt (bound e₂) (by omega)) e₁ e₂ h da db

theorem factor {r s u v : ℕ} (hr : 0<r) (hu : 0<u) (he : r*s=u*v) :
    ∃ d e R T : ℕ, 0<d ∧ 0<R ∧ 0<T ∧ R.Coprime T ∧
      r=d*R ∧ u=d*T ∧ v=R*e ∧ s=T*e := by
  let d := Nat.gcd r u
  let R := r/d
  let T := u/d
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ hr
  have hR : r=d*R := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r u)).symm
  have hT : u=d*T := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r u)).symm
  have Rp : 0<R := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.ne_of_gt hr) (hR.trans ((congrArg (d * ·) h).trans (Nat.mul_zero _)))
  have Tp : 0<T := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.ne_of_gt hu) (hT.trans ((congrArg (d * ·) h).trans (Nat.mul_zero _)))
  have co : R.Coprime T := Nat.coprime_div_gcd_div_gcd dp
  have assoc : R*s=T*v := by
    apply Nat.mul_left_cancel dp
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←hR,←hT]
    exact he
  have hv : R ∣ T*v := assoc ▸ dvd_mul_right R s
  obtain ⟨e,hve⟩ := co.dvd_of_dvd_mul_left hv
  refine ⟨d,e,R,T,dp,Rp,Tp,co,hR,hT,hve,?_⟩
  apply Nat.mul_left_cancel Rp
  rw [assoc,hve]
  ring

end PalletLoading.Lines
