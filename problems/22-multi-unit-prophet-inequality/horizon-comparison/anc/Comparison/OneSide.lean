import Comparison.LateStart
import Comparison.JointBill

/-! Only the second inequality of the two-sided slope test is
needed by the new clock. The local choice q is independent of time. -/
namespace Prophet58.Encounter.Wait
open Set Channel
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500

variable {L k m j : ℕ} {s μ u v p x y z q K M t δ : ℝ} {W H : ℝ → ℝ}
  {c : Clock}

def direction (L : ℕ) (t δ s u v : ℝ) :=
  ∀ X : ℝ, 0 ≤ X → s*(1-t*X-kernel L X) ≤ u-δ*X*u-v

structure Contact (L j : ℕ) (t δ K M s μ u v y : ℝ) (W H : ℝ → ℝ) : Prop where
  guard : direction L t δ s u v
  price : ∀ x ∈ Icc 0 y, ∀ z ∈ Icc y 1, ∀ l : ℝ, 0 ≤ l →
    l*K*(W x-W y+u*(y-x)) + M*(W z-W y+v*(y-z)) ≤ H z+μ*l^(j+1)

theorem ofBill (a : Bill L j t δ K M s μ u v y W H) :
    Contact L j t δ K M s μ u v y W H :=
  ⟨a.trial.bound,a.price⟩

theorem direction.price (a : direction L t δ s u v) (lp : 0 < L)
    (lo : L ≤ m+2) (sg : 0 ≤ s) (rate : M = (m:ℝ)+2)
    (dt : M*δ = 1) (hq : q ∈ Icc (0:ℝ) 1) :
    s*(1-t*(M*(1-q))-q^(m+2)) ≤ q*u-v := by
  let X := M*(1-q)
  have mp : 0 < M := by rw [rate]; positivity
  have h := a X (mul_nonneg mp.le (sub_nonneg.mpr hq.2))
  have f : kernel (m+2) X = q^(m+2) := by
    unfold kernel
    have e : ((m+2:ℕ):ℝ) = M := by rw [rate];push_cast;rfl
    rw [e,show X/M=1-q from mul_div_cancel_left₀ _ mp.ne',
      sub_sub_cancel,max_eq_right hq.1]
  have e : δ*X = 1-q := by
    rw [show X = M*(1-q) by rfl, ← mul_assoc,mul_comm δ,dt,one_mul]
  have r := kernel_mono lp lo X
  rw [f] at r
  rw [e] at h
  change s*(1-t*X-q^(m+2)) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left r sg]

theorem cross (a : direction L t δ s u v) (lp : 0 < L)
    (lo : L ≤ m+2) (sg : 0 ≤ s) (rate : M = (m:ℝ)+2)
    (dt : M*δ = 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hr : p*(y-x) = q*((1-p)*(z-y))) (pos : 0 ≤ (1-p)*(z-y)) :
    s*(offset m p x y z q - ((mix p x z-y)*M)*t) ≤
        p*u*(y-x)+(1-p)*v*(y-z) := by
  have d := mul_le_mul_of_nonneg_right (a.price lp lo sg rate dt hq) pos
  have delta : mix p x z-y = (1-q)*((1-p)*(z-y)) := by
    unfold mix
    linarith only [hr]
  have shift : offset m p x y z q = (1-q^(m+2))*((1-p)*(z-y)) := by
    have l := congrArg (fun w => ((m:ℝ)+2)*q^(m+1)*w) hr
    dsimp only at l
    unfold offset passMass takeMass
    rw [pow_succ q (m+1)]
    linarith only [l]
  rw [shift,delta]
  have r := congrArg (fun w => u*w) hr
  dsimp only at r
  linarith only [d,r]

theorem pay_charge (kp : 0 < K) (mp : 0 < M) (hp : p ∈ Ioo (0:ℝ) 1)
    (μ : ℝ) (j : ℕ) :
    (1-p)*((M/K*odds p)*K) = M*p ∧
    (1-p)*(μ*(M/K*odds p)^(j+1)) = M*(Support.factor K M μ j * pay j p) := by
  have d := sub_pos.mpr hp.2
  constructor
  · unfold odds
    field_simp
    ring
  · unfold Support.factor pay
    rw [mul_pow]
    field_simp
    ring

theorem Contact.cost (a : Contact L j t δ K M s μ u v y W H)
    (kp : 0 < K) (mp : 0 < M) (hp : p ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc 0 y) (hz : z ∈ Icc y 1) :
    p*W x+(1-p)*W z + (p*u*(y-x)+(1-p)*v*(y-z)) ≤
      W y + (1-p)/M*H z + Support.factor K M μ j * pay j p := by
  have d := sub_pos.mpr hp.2
  have l : 0 ≤ M/K*odds p := by
    unfold odds
    exact mul_nonneg (div_nonneg mp.le kp.le) (div_nonneg hp.1.le d.le)
  obtain ⟨r,e⟩ := pay_charge kp mp hp μ j
  have f := mul_le_mul_of_nonneg_left (a.price _ hx _ hz _ l) d.le
  rw [mul_add,← mul_assoc _ (_*K),r,mul_add (1-p),e] at f
  apply le_of_mul_le_mul_left _ mp
  rw [mul_add M (W y + _) _,mul_add M (W y),← mul_assoc M (_ / M),mul_div_cancel₀ _ mp.ne']
  linarith only [f]

theorem Contact.requirement
    (a : Contact L j t δ (k+1) c.M s μ u v y W H)
    (lp : 0 < L) (lo : L ≤ m+2) (sp : 0 < s) (rate : c.M = (m:ℝ)+2)
    (dt : c.M*δ=1) (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc 0 y)
    (hz : z ∈ Icc y 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hr : p*(y-x) = q*((1-p)*(z-y))) :
    row c m p x y z q (Support.price k m j s μ p) t (fun x => W x/s) (fun x => H x/s) := by
  have l := cross a.guard lp lo sp.le rate dt hq hr
    (mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hz.1))
  have r := a.cost (by positivity) c.pos hp hx hz
  unfold row Support.price
  rw [← rate]
  have w (a b : ℝ) : s * (a*(b/s)) = a*b := by
    rw [mul_left_comm,mul_div_cancel₀ _ sp.ne']
  apply le_of_mul_le_mul_left _ sp
  simp only [mul_add s,w,mul_div_cancel₀ _ sp.ne']
  linarith only [l,r]

#print axioms Contact.requirement
end
end Prophet58.Encounter.Wait
