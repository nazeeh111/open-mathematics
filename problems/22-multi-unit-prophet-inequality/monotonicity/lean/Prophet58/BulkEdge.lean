import Prophet58.BulkPeak
import Prophet58.BulkMills

/-! A finite telescoping certificate for each of the two sides of the
stopped moment. The extra term at the far end of the sum is a
multiple of the central binomial mass. -/
namespace Prophet58.Bulk
noncomputable section
open Real Finset

theorem choose_increment (k i : ℕ) :
    ((k+i).choose i:ℝ)*(k+1+i:ℝ) =
      ((k+(i+1)).choose (i+1):ℝ)*(i+1:ℝ) := by
  have e := Nat.choose_mul_succ_eq (k+i) k
  rw [Nat.choose_symm_add (a := k) (b := i), show k+i+1-k=i+1 by omega,
    show k+i+1=k+(i+1) by omega,Nat.choose_symm_add (a := k) (b := i+1)] at e
  rw [show (k:ℝ)+1+i=k+(i+1) by ring]
  exact_mod_cast e

theorem choose_end (k m : ℕ) :
    ((k+m).choose m:ℝ)*(k+1+m:ℝ) =
      ((k+1+m).choose m:ℝ)*(k+1:ℝ) := by
  have e := Nat.choose_mul_succ_eq (k+m) m
  rw [show k+m+1-m=k+1 by omega,show k+m+1=k+1+m by omega] at e
  exact_mod_cast e

theorem advance (a b s : ℝ) (k m i : ℕ) :
    edgeTerm a b s k m (i+1)*(i+1:ℝ)*exp (-s) =
    edgeTerm a b s k m i*(k+1+i:ℝ)*b := by
  have t : exp (-s*((m:ℝ)-((i:ℝ)+1)))*exp (-s) = exp (-s*((m:ℝ)-i)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold edgeTerm
  rw [Nat.cast_succ,pow_succ b i,← t]
  linear_combination
    -a^(k+1)*b^i*b*exp (-s*((m:ℝ)-((i:ℝ)+1)))*exp (-s)*choose_increment k i

theorem edge_last (k m : ℕ) {a : ℝ} (b s : ℝ)
    (ha : a=(k+1:ℝ)/(k+1+m:ℝ)) :
    edgeTerm a b s k m m = a*peak (k+1) m a b := by
  have v : ((k+m).choose m:ℝ) = a*((k+1+m).choose m:ℝ) := by
    rw [ha,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm ((k:ℝ)+1) _]
    exact choose_end k m
  rw [edgeTerm,peak,sub_self,mul_zero,exp_zero,v]
  ring

def front (a b s d : ℝ) (k m i : ℕ) :=
  edgeTerm a b s k m i*((i:ℝ)/m)*mills (((m:ℝ)-i)*d+d)

variable {a b d e h s : ℝ} {k m : ℕ}

theorem next_term (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < (m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hde : d*e=1/(k+1+m:ℝ)) (hs : exp (-s)*(1+3*d) ≤ 1) (i : ℕ) :
    edgeTerm a b s k m i*((1+3*d)*(1-e*(((m:ℝ)-i)*d))) ≤
      edgeTerm a b s k m (i+1)*(((i:ℝ)+1)/m) := by
  have f : ((k:ℝ)+1+i)*b=(m:ℝ)*(1-e*(((m:ℝ)-i)*d)) := by
    rw [show e*(((m:ℝ)-i)*d)=((m:ℝ)-i)*(d*e) by ring,hde,mb]
    field_simp
    ring
  have g := advance a b s k m i
  rw [mul_assoc _ ((k:ℝ)+1+i) b,f] at g
  have p : 0 ≤ edgeTerm a b s k m (i+1)*((i:ℝ)+1) := by unfold edgeTerm;positivity
  have u := mul_le_mul_of_nonneg_left hs p
  rw [← mul_div_assoc,le_div_iff₀ hm]
  rw [← mul_assoc, g] at u
  linarith only [u]

theorem front_step (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < (m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hd : 0 ≤ d) (he : 0 ≤ e) (hh : h ≤ 1/10000) (h₀ : d+e=h)
    (hde : d*e=1/(k+1+m:ℝ)) (hdh : (m:ℝ)*d*h=1)
    (hs : exp (-s)*(1+3*d) ≤ 1) {i : ℕ} (hi : i < m) :
    d*edgeTerm a b s k m i ≤ front a b s d k m (i+1)-front a b s d k m i := by
  let y := ((m:ℝ)-i)*d
  have y0 : 0 ≤ y := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le)) hd
  have j : 1-h*y=(i:ℝ)/m := by
    rw [eq_div_iff hm.ne']
    unfold y
    linear_combination ((i:ℝ)-m)*hdh
  have g := mills_step hd he y0 h₀ hh
  rw [j] at g
  have t := mul_le_mul_of_nonneg_right g (show 0 ≤ edgeTerm a b s k m i by
    unfold edgeTerm;positivity)
  have v := mul_le_mul_of_nonneg_right (next_term ha hb hm mb hde hs i) (mills_nn y)
  rw [front,front,Nat.cast_succ,show ((m:ℝ)-(↑i+1))*d+d=y by unfold y;ring]
  unfold y at *
  linarith only [t,v]

theorem edge_bound (ha : 0 < a) (hb : 0 < b) (hm : 0 < (m:ℝ))
    (ka : a=(k+1:ℝ)/(k+1+m:ℝ)) (mb : b=(m:ℝ)/(k+1+m:ℝ))
    (hd : d=a*h) (he : 0 ≤ e) (hp : 0 < h) (hh : h ≤ 1/10000) (h₀ : d+e=h)
    (hde : d*e=1/(k+1+m:ℝ)) (hdh : (m:ℝ)*d*h=1)
    (hs : exp (-s)*(1+3*d) ≤ 1) :
    h*edge a b s (k+1) m ≤ 306/1000*peak (k+1) m a b := by
  have d0 : 0 ≤ d := hd.symm ▸ (mul_nonneg ha.le hp.le)
  have d1 : d ≤ 1 := by linarith only [he,hh,h₀]
  have q := sum_le_sum (s := range m) (fun i hi =>
    front_step ha hb hm mb d0 he hh h₀ hde hdh hs (mem_range.mp hi))
  rw [sum_range_sub,← mul_sum,front,front,edge_last k m b s ka,div_self hm.ne',
    sub_self,zero_mul,zero_add,Nat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero] at q
  have r := mul_le_mul_of_nonneg_left (mills_upper d0 d1)
    (show 0 ≤ a*peak (k+1) m a b by unfold peak;positivity)
  rw [edge]
  rw [hd] at q r
  apply le_of_mul_le_mul_left _ ha
  linarith only [q,r]

end
end Prophet58.Bulk
