import Prophet58.ChannelRoute
import Prophet58.PairJump
import Prophet58.ChannelBill
import Prophet58.ChannelVertex

/-! The one-step comparison in raw ordinate units. Both branches
use one supporting line at the point reached after a rejection. -/
namespace Prophet58.Channel
noncomputable section
open Set
set_option maxHeartbeats 1100000

def charge (m : Meta) (K M : ℝ) := m.zone.scaleX*weight m.mu*coeff K M m.j

def amount (a : Face) (M x : ℝ) := heightAt a.v x + a.lift/M

variable {m : Meta} {a b : Face} {K M p h x z c : ℝ}

theorem charge_sum (m : Meta) (K M d : ℝ) (r : Tree) :
    sumFee (fun p => charge m K M*pay m.j p/d) r =
      charge m K M*sumFee (pay m.j) r/d := by
  induction r with
  | full | forced => simp [sumFee]
  | step _ _ _ _ _ l u =>
    simp only [sumFee,l,u,mix]
    ring

theorem charge_nn (m : Meta) (hk : 0 < K) (hm : 0 < M) (hp : 0 < p)
    (hu : p < 1) : 0 ≤ charge m K M*pay m.j p := by
  have t := weight_nn m.mu
  have y := sub_pos.mpr hu
  unfold charge Band.scaleX coeff pay odds
  positivity

theorem charge_eq (m : Meta) (K M p : ℝ) :
    (1-p)/M * power m (M/K*odds p) = charge m K M*pay m.j p := by
  simp only [charge,power,pay,coeff,mul_pow]
  ring

theorem distribute (hk : 0 < K) (hm : 0 < M) (hs : K*h^2=1)
    (hu : p < 1) (r : M/K*odds p*z ≤ h^2*(x+power m (M/K*odds p))) :
    p*z ≤ (1-p)/M*x+charge m K M*pay m.j p := by
  rw [← charge_eq,← mul_add]
  have v := sub_pos.mpr hu
  have l : (1-p)/M*K*(M/K*odds p*z) = p*z := by unfold odds;field_simp;ring
  have b := mul_le_mul_of_nonneg_left r (show 0 ≤ (1-p)/M*K by positivity)
  rw [l,mul_assoc _ K,← mul_assoc K,hs,one_mul] at b
  exact b

theorem time_deduction (r : Follows a b) (f : b.time-a.time=1/M) (x : ℝ) :
    amount a M x + heightAt b.d x/M ≤ amount b M x := by
  have d := r.height x
  rw [f] at d
  unfold amount
  simp only [div_eq_mul_inv] at d ⊢
  linarith only [d]

theorem comparison (u : Bent b.v) (r : Follows a b) (f : b.time-a.time=1/M)
    (hu : p < 1)
    (law : p*remainder b.v x z ≤ (1-p)/M*heightAt b.d x+c) :
    mix p (amount b M (x-z)) (amount a M x) ≤ amount b M (x-p*z)+c := by
  have s := u.support x (x-p*z)
  have d := mul_le_mul_of_nonneg_left (time_deduction r f x) (sub_nonneg.mpr hu.le)
  unfold mix amount
  unfold amount at d
  unfold remainder at law
  simp only [div_eq_mul_inv] at d law ⊢
  linarith only [s,d,law]

theorem comparison_div {d y z : ℝ} (hd : 0 < d) (h : mix p x y ≤ z+c) :
    mix p (x/d) (y/d) ≤ z/d + c/d := by
  unfold mix at *
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right h hd.le

theorem jump_le {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ (n:ℝ)+2) :
    1+feedback n y-y ≤ 1 := by
  obtain ⟨v,hv,r,s⟩ := Pair.chart n hy hu
  rw [s,r]
  have e := pow_le_pow_of_le_one hv.1 hv.2 (show n+1 ≤ n+2 by omega)
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (n:ℝ)+1 by positivity),
    pow_nonneg hv.1 (n+1)]

end
end Prophet58.Channel
