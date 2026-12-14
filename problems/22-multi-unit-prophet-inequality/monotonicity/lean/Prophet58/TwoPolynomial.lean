import Prophet58.LogSandwich

/-!
The comparisons below are polynomial identities with rational
coefficients. Collect successive coefficients at t=2x and write the
polynomial as a positive constant plus a sum of nonnegative terms.
-/

namespace Prophet58.Second
noncomputable section

def price (x : ℝ) := 1/2+(29/200)*((2+2*x)*(1387/1000)-x/2)

def theta (x : ℝ) := (1+2*x)*lowlog x - price x - 1

def obstacle (x u : ℝ) :=
  (1+2*x)^2/16+(1+2*x)/2+16*(1+x/2)^2*(u-1)-8*(1+x/2)

def major (x : ℝ) :=
  obstacle x ((1649/1000)*(1-correction x+(correction x)^2/2))

def num (x : ℝ) :=
  (1+2*x)*(2*(1+x)^2+2*x^2/3) - (price x + 1)*(1+x)^3

def excess (x : ℝ) :=
  (2718/1000)*((1+x)^9+num x*(1+x)^6+(num x)^2*(1+x)^3/2+(num x)^3/6)
    - major x*(1+x)^9

theorem num_eq (x : ℝ) (hx : 0 ≤ x) : num x = theta x * (1+x)^3 := by
  unfold num theta lowlog
  field_simp
  ring

theorem excess_eq (x : ℝ) (hx : 0 ≤ x) :
    excess x = ((2718/1000)*(1+theta x+(theta x)^2/2+(theta x)^3/6)
      - major x)*(1+x)^9 := by
  rw [excess,num_eq x hx]
  ring

set_option maxHeartbeats 3000000 in
theorem num_positive {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 < num x := by
  have eq : num x = 1/100 +
      (8777/100000)*(2*x)^0*(1-2*x) +
      (26739/25000)*(2*x)^1*(1-2*x) +
      (618677/300000)*(2*x)^2*(1-2*x) +
      (568199/240000)*(2*x)^3*(1-2*x) +
      (11265061/4800000)*(2*x)^4 := by
    unfold num price
    ring
  have hp : 0 ≤ 1-2*x := by linarith
  rw [eq]
  positivity

set_option maxHeartbeats 3000000 in
theorem excess_positive {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 < excess x := by
  have eq : excess x = 1/100 +
      (40652869264636149/1000000000000000000)*(2*x)^0*(1-2*x) +
      (301632237710715209/500000000000000000)*(2*x)^1*(1-2*x) +
      (3590103807490317721/1500000000000000000)*(2*x)^2*(1-2*x) +
      (60649433018906737813/12000000000000000000)*(2*x)^3*(1-2*x) +
      (979541838896899913801/144000000000000000000)*(2*x)^4*(1-2*x) +
      (307622585496295017529/48000000000000000000)*(2*x)^5*(1-2*x) +
      (666679997889583212733/144000000000000000000)*(2*x)^6*(1-2*x) +
      (864587528073927755609/288000000000000000000)*(2*x)^7*(1-2*x) +
      (5033427701976653321167/2304000000000000000000)*(2*x)^8*(1-2*x) +
      (61990802072732919591/32000000000000000000)*(2*x)^9*(1-2*x) +
      (726570112276399716811/384000000000000000000)*(2*x)^10*(1-2*x) +
      (1159265301824555827709/614400000000000000000)*(2*x)^11*(1-2*x) +
      (23178300599136093914377/12288000000000000000000)*(2*x)^12*(1-2*x) +
      (69533484688033281743131/36864000000000000000000)*(2*x)^13*(1-2*x) +
      (23177798169448593914377/12288000000000000000000)*(2*x)^14*(1-2*x) +
      (69533388066939531743131/36864000000000000000000)*(2*x)^15 := by
    unfold excess num price major obstacle correction
    ring
  have hp : 0 ≤ 1-2*x := by linarith
  rw [eq]
  positivity

theorem exp_obstacle {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    major x < Real.exp ((1+2*x)*lowlog x - price x) := by
  have d : 0 < theta x := by
    have h := num_positive hx hu
    rw [num_eq x hx] at h
    exact (mul_pos_iff_of_pos_right (by positivity : (0:ℝ)<(1+x)^3)).mp h
  have e := excess_positive hx hu
  rw [excess_eq x hx] at e
  have l := sub_pos.mp ((mul_pos_iff_of_pos_right
    (by positivity : (0:ℝ)<(1+x)^9)).mp e)
  rw [show (1+2*x)*lowlog x - price x = 1+theta x by unfold theta; ring]
  exact l.trans_le (exp_cubic d.le)

end
end Prophet58.Second
