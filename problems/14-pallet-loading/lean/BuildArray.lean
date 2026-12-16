import CyclicPacking
import ArrayArithmetic

namespace PalletLoading.Lines

/-- A constant number of integers describes the board and its grid counts. -/
def Pattern (W H a b K : ℕ) : Prop :=
  ∃ T R N C D M d e : ℕ,
    0 < T ∧ 0 < R ∧ N*a = D*b+d ∧ M*a = C*b+e ∧
    W=T*(N*a)+R*(D*b) ∧ H=R*(M*a)+T*(C*b) ∧ K=R*T*d*e

variable {W H a b K A B C D n : ℕ}

theorem Pattern.fits (ha : 0<a) (hb : 0<b) (area : W*H=n*(a*b)+K)
    (h : Pattern W H a b K) : RealPacks W H a b n := by
  obtain ⟨T,R,N,C,D,M,d,e,_,_,hN,hM,rfl,rfl,rfl⟩ := h
  have hz := Cyclic.cyclic_area T R N C D M a b d e hN hM
  have hn := Nat.mul_right_cancel (Nat.mul_pos ha hb)
    (Nat.add_right_cancel (area.symm.trans hz))
  rw [hn]
  exact Cyclic.cyclic_real T R N C D M a b d e hN hM

theorem flip_tiles (h : RealPacks W H a b n) : RealPacks W H b a n := by
  obtain ⟨w,h,orient,fit⟩ := h
  exact ⟨w,h,fun i => (orient i).symm,fit⟩

theorem from_products {r s u v : ℤ}
    (kp : 0<K) (hh : H = a*A + b*B) (hw : W = a*C + b*D)
    (rs : r*s=K) (uv : u*v=K)
    (eh : r*(↑b*↑B)+u*(↑a*↑A)=K) (ew : s*(↑b*↑D)+v*(↑a*↑C)=K)
    (dr : (a:ℤ) ∣ (W:ℤ)-r) (ds : (a:ℤ) ∣ (H:ℤ)-s)
    (du : (b:ℤ) ∣ (W:ℤ)-u) (dv : (b:ℤ) ∣ (H:ℤ)-v)
    (neg : r<0 ∧ s<0 ∧ 0<u ∧ 0<v) :
    Pattern W H a b K := by
  obtain ⟨r₀,hr⟩ : ∃ x : ℕ, r = -(x:ℤ) := ⟨(-r).toNat,by omega⟩
  obtain ⟨s₀,hs⟩ : ∃ x : ℕ, s = -(x:ℤ) := ⟨(-s).toNat,by omega⟩
  obtain ⟨u₀,hu⟩ : ∃ x : ℕ, u=(x:ℤ) := ⟨u.toNat,by omega⟩
  obtain ⟨v₀,hv⟩ : ∃ x : ℕ, v=(x:ℤ) := ⟨v.toNat,by omega⟩
  subst r; subst s; subst u; subst v
  rw [neg_mul_neg] at rs
  have hrk : r₀*s₀=K := by exact_mod_cast rs
  have huk : u₀*v₀=K := by exact_mod_cast uv
  obtain ⟨d,e,R,T,dp,rp,tp,co,h₁,h₂,h₃,h₄⟩ := factor
    (show 0<r₀ by omega) (show 0<u₀ by omega) (hrk.trans huk.symm)
  subst r₀; subst u₀; subst v₀; subst s₀
  have ep : 0<e := by
    by_contra he
    simp [Nat.eq_zero_of_not_pos he] at hrk
    omega
  have k : K = R*T*d*e := by rw [←hrk]; ring
  have east : T*(a*A)=R*(b*B)+T*(R*e) := by
    apply Nat.mul_left_cancel dp
    have z : (d:ℤ)*(↑T*(↑a*↑A))=↑d*(↑R*(↑b*↑B)+↑T*(↑R*↑e)) := by
      rw [k] at eh
      push_cast at eh
      linear_combination eh
    exact_mod_cast z
  have north : R*(a*C)=T*(b*D)+R*(T*d) := by
    apply Nat.mul_left_cancel ep
    have z : (e:ℤ)*(↑R*(↑a*↑C))=↑e*(↑T*(↑b*↑D)+↑R*(↑T*↑d)) := by
      rw [k] at ew
      push_cast at ew
      linear_combination ew
    exact_mod_cast z
  rw [hw,sub_neg_eq_add] at dr
  rw [hh,sub_neg_eq_add] at ds
  rw [hw, Nat.mul_comm d T] at du
  rw [hh] at dv
  push_cast at dr ds du dv
  rw [mul_comm (d:ℤ) (R:ℤ)] at dr
  obtain ⟨M,C',hA,hB,hMC⟩ := band co tp east ds dv
  obtain ⟨N,D',hC,hD,hND⟩ := band co.symm rp north dr du
  exact ⟨T,R,N,C',D',M,d,e,tp,rp,hND,hMC,
    hw.trans (congrArg₂ (· + ·) hC hD),hh.trans (congrArg₂ (· + ·) hA hB),k⟩

#print axioms from_products
#print axioms Pattern.fits

end PalletLoading.Lines
