import Prophet58.MomentSound
import Prophet58.MomentEdge
import Prophet58.BulkMoment

/-! Use the two polynomial bounds in the entropy comparison for
the actual optimum. Neither budget has a finite upper endpoint. -/
namespace Prophet58.Moment
noncomputable section
open Real

variable {a d e h k m : ℝ}

theorem discount (hd : 0 ≤ d) {x : ℝ} (hx : 2 ≤ x) :
    exp (-d*x)*(1+d*rho d x) ≤ 1 := by
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact upper_series hd (by linarith only [hx])

theorem price (ha : 0 < a) (hb : a < 1) (hh : 0 < h)
    (hd : d=a*h) (he : e=(1-a)*h) {x : ℝ} (hx : 2 ≤ x) :
    exp (-forcePrice a (h*x))*(1+d*rho h x+e*rho h x) ≤ 1+d*rho h x := by
  have b := sub_pos.mpr hb
  rw [forcePrice,neg_neg,exp_log (by positivity)]
  have y := discount hh.le hx
  rw [neg_mul] at y
  rw [hd,he]
  linarith only [mul_le_mul_of_nonneg_left y b.le]

def adjust (k m : ℝ) :=
  (1/k + 1/m - 1/(k+m))/12 - (1/k^3 + 1/m^3)/120

theorem adjust_eq (hk : 0 < k) (hm : 0 < m)
    (sum : d+e=h) (u : d*e=1/(k+m)) (v : m*d*h=1) (w : k*e*h=1) :
    correction d e = adjust k m := by
  have dk : d*h=1/m := (eq_div_iff hm.ne').mpr (by linarith only [v])
  have em : e*h=1/k := (eq_div_iff hk.ne').mpr (by linarith only [w])
  unfold correction adjust cube
  rw [show d*(d+e)+e*e=e*h+d*h-d*e by rw [← sum]; ring,
    show (d+e)*((d+e)*(d+e))*(d*(d*d)+e*(e*e)) = (e*h)^3+(d*h)^3 by rw [← sum]; ring,
    u,dk,em]
  simp only [div_pow,one_pow]
  ring

theorem ranges (hk : 4 ≤ k) (hm : 4 ≤ m)
    (hd : 0 ≤ d) (he : 0 ≤ e) (sum : d+e=h)
    (v : m*d*h=1) (w : k*e*h=1) :
    d ≤ 1/2 ∧ e ≤ 1/2 := by
  rw [← sum] at v w
  have f := mul_le_mul_of_nonneg_right hm (mul_nonneg hd (add_nonneg hd he))
  have g := mul_le_mul_of_nonneg_right hk (mul_nonneg he (add_nonneg hd he))
  constructor
  · by_contra! ht
    nlinarith only [f,v,ht,mul_nonneg hd he]
  · by_contra! ht
    nlinarith only [g,w,ht,mul_nonneg hd he]

theorem combine {z l v x y : ℝ} (hh : 0 < h) (hl : 0 < l)
    (ha : h*x ≤ l*y) (hb : y ≤ 399/1000*h*exp (-v))
    (hc : 399/1000*l < exp (-z)) : x < exp (-v-z) := by
  have hv : 0 < h*exp (-v) := by positivity
  rw [sub_eq_add_neg,exp_add]
  apply lt_of_mul_lt_mul_left _ hh.le
  linarith only [ha,mul_le_mul_of_nonneg_left hb hl.le,mul_lt_mul_of_pos_left hc hv]

theorem moment {k m : ℕ} (hk : 4 ≤ k+1) (hm : 4 ≤ m+2)
    (hh : 0 < h) (hs : (k+1:ℝ)*(m+2:ℝ)*h^2=(k+1:ℝ)+(m+2:ℝ))
    (ha : a=rate k m) (hd : d=a*h) (he : e=(1-a)*h)
    (ok : margin d e) :
    stoppedMoment a (h*tiltL d e) (forcePrice a (h*tiltR d e)) (k+1) (m+2)
      < exp (-(correction d e)-number d e) := by
  have kp : 0 < (k+1:ℝ) := by positivity
  have mp : 0 < (m+2:ℝ) := by positivity
  have ka : a=(k+1:ℝ)/((k+1:ℝ)+(m+2:ℝ)) := by
    rw [show (k+1:ℝ)+(m+2:ℝ)=k+m+3 by ring]
    exact ha
  have pa : 0 < a := by rw [ha]; exact (rate_bounds k m).1
  have ua : a < 1 := by rw [ha]; exact (rate_bounds k m).2
  have pb := sub_pos.mpr ua
  obtain ⟨mb,u,v,w⟩ := Bulk.unit_eq kp mp ka hs
  rw [← hd,← he] at u
  rw [← hd] at v
  rw [← he] at w
  have hl : 0 ≤ d := hd.symm ▸ (mul_nonneg pa.le hh.le)
  have hu : 0 ≤ e := he.symm ▸ (mul_nonneg pb.le hh.le)
  have sum : d+e=h := by rw [hd,he];ring
  have ⟨dl,eu⟩ := ranges (by exact_mod_cast hk) (by exact_mod_cast hm) hl hu sum v w
  obtain ⟨xl,yr⟩ := tilts hl hu dl eu
  have f := central (k+1) (m+2) (by positivity) hm hh
    (show a=_ by push_cast;exact ka) (show 1-a=_ by push_cast;exact mb) (by push_cast;exact hs)
  have f' : Bulk.peak (k+1) (m+2) a (1-a) ≤ 399/1000*h*exp (-correction d e) := by
    rw [adjust_eq kp mp sum u v w,adjust]
    push_cast at f
    exact f
  obtain ⟨L,R,t⟩ := ok
  have x := discount hl xl
  rw [neg_mul,show d*tiltL d e=a*(h*tiltL d e) by rw [hd,mul_assoc]] at x
  have p := rho_lower hh.le yr
  have p0 : 1 ≤ 1+d*rho (d+e) (tiltR d e) := by
    rw [sum]
    exact le_add_of_nonneg_right (mul_nonneg hl (by linarith only [p]))
  have ht := price pa ua hh hd he yr
  have pL : 0 < ((k+1:ℕ):ℝ) := by positivity
  have pR : 0 < ((m+2:ℕ):ℝ) := by positivity
  have left := simple (k := k) (h := d+e) L pa pb pR
    (by push_cast;exact ka) (by push_cast;exact mb) (by rw [sum,hd])
    (by rwa [sum]) rfl (by push_cast;exact u)
    (by push_cast;rw [sum];exact v) le_rfl (rho_lower hl xl) x
  have right := simple (k := m+1) (h := e+d) R pb pa pL
    (by push_cast;rw [mb];ring) (by push_cast;rw [ka];ring)
    (by rw [add_comm e d,sum,he]) (by rw [add_comm e d,sum];exact hh) rfl
    (by push_cast;rw [mul_comm e d,u];ring)
    (by push_cast;rw [add_comm e d,sum];exact w) p0 (by rw [sum];exact p)
    (s := forcePrice a (h*tiltR d e)) (by rw [sum];exact ht)
  have hr : 0 < 1/L.t0+(1+d*rho (d+e) (tiltR d e))/R.t0 :=
    add_pos (one_div_pos.mpr L.pos0) (div_pos (zero_lt_one.trans_le p0) R.pos0)
  have hz := (signs hl hu dl eu).2
  refine combine hh hr ?_ f' (t.trans_le (under hz))
  rw [Bulk.peak_flip] at right
  change h*(edge a (1-a) (a*(h*tiltL d e)) (k+1) (m+2)
    +edge (1-a) a _ (m+2) (k+1)) ≤ _
  conv_lhs at right => rw [add_comm e d]
  have j : ∀ x : ℝ, (d+e)*x = h*x := fun x => by rw [sum]
  rw [← j,mul_add]
  conv_rhs => rw [add_mul]
  exact add_le_add left right

end
end Prophet58.Moment
