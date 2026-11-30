import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.Choose.Basic

namespace HallCollection

variable {G : Type*} [Group G]

/-- The right commutator, so that a*b = b*a*[a,b]. -/
def bracket (a b : G) : G := a⁻¹ * b⁻¹ * a * b

private theorem comm_bracket {z a b : G} (ha : Commute z a) (hb : Commute z b) :
    Commute z (bracket a b) := ((ha.inv_right.mul_right hb.inv_right).mul_right ha).mul_right hb

private theorem conj_bracket (a b : G) :
    MulAut.conj b⁻¹ a = a * bracket a b := by simp [bracket, mul_assoc]

private theorem conj_fixed {a b : G} (hab : Commute a b) :
    MulAut.conj b⁻¹ a = a := by
  simp only [MulAut.conj_apply, inv_inv, mul_assoc, hab.eq, inv_mul_cancel_left]

private theorem push (z s : G) : z * s = s * MulAut.conj s⁻¹ z := by simp [mul_assoc]

private def tail (c u v : G) (a b d : ℕ) := c^a * u^b * v^d

private theorem tail_mul {c u v : G} (uc : Commute u c) (vc : Commute v c)
    (vu : Commute v u) (a b d a' b' d' : ℕ) :
    tail c u v a b d * tail c u v a' b' d' = tail c u v (a+a') (b+b') (d+d') := by
  simp only [tail, pow_add, mul_assoc]
  rw [((vc.pow_left d).pow_right a').left_comm, ((uc.pow_left b).pow_right a').left_comm,
    ((vu.pow_left d).pow_right b').left_comm]

private theorem push_x {x c u v : G} (cu : Commute c u)
    (ux : Commute u x) (vx : Commute v x) (cx : MulAut.conj x⁻¹ c = c*u)
    (a b d : ℕ) : tail c u v a b d * x = x * tail c u v a (a+b) d := by
  rw [push, tail, map_mul, map_mul, map_pow, map_pow, map_pow, cx, conj_fixed ux,
    conj_fixed vx, cu.mul_pow, tail, pow_add]
  simp only [mul_assoc]

private theorem push_y {y c u v : G} (cv : Commute c v) (vu : Commute v u)
    (uy : Commute u y) (vy : Commute v y) (cy : MulAut.conj y⁻¹ c = c*v)
    (a b d : ℕ) : tail c u v a b d * y = y * tail c u v a b (a+d) := by
  rw [push, tail, map_mul, map_mul, map_pow, map_pow, map_pow, cy, conj_fixed uy,
    conj_fixed vy, cv.mul_pow, tail, pow_add]
  simp only [mul_assoc, ((vu.pow_left a).pow_right b).left_comm]

/-- Collection for arbitrary natural powers. The two triple commutators
need only commute with x and y, as happens in nilpotency class at most three. -/
theorem hall_power (x y : G)
    (ux : Commute (bracket (bracket y x) x) x)
    (uy : Commute (bracket (bracket y x) x) y)
    (vx : Commute (bracket (bracket y x) y) x)
    (vy : Commute (bracket (bracket y x) y) y) (n : ℕ) :
    (x*y)^n = x^n * y^n * (bracket y x)^(n.choose 2) *
      (bracket (bracket y x) x)^(n.choose 3) *
      (bracket (bracket y x) y)^(n.choose 2 + 2*n.choose 3) := by
  let c := bracket y x
  let u := bracket c x
  let v := bracket c y
  have uc : Commute u c := comm_bracket uy ux
  have vc : Commute v c := comm_bracket vy vx
  have vu : Commute v u := comm_bracket vc vx
  have px := push_x uc.symm ux vx (conj_bracket c x)
  have py := push_y vc.symm vu uy vy (conj_bracket c y)
  have tm := tail_mul uc vc vu
  have yc (m : ℕ) : (y*c)^m = y^m * tail c u v m 0 (m.choose 2) := by
    induction m with
    | zero => simp [tail]
    | succ m ih =>
      rw [pow_succ, ih]
      calc
        _ = y^m * (tail c u v m 0 (m.choose 2) * y) * c := by simp only [mul_assoc]
        _ = y^(m+1) * (tail c u v m 0 (m + m.choose 2) * tail c u v 1 0 0) := by
          rw [py, pow_succ]; simp [tail, mul_assoc]
        _ = _ := by rw [tm]; simp [Nat.choose_succ_succ]
  suffices main : (x*y)^n = x^n * y^n * tail c u v (n.choose 2) (n.choose 3)
      (n.choose 2 + 2*n.choose 3) by simpa only [tail,c,u,v,mul_assoc] using main
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    let A := n.choose 2
    let B := n.choose 3
    let D := A + 2*B
    rw [pow_succ, ih]
    change (x^n * y^n * tail c u v A B D) * (x*y) = _
    calc
      _ = x^n * (y^n * x) * tail c u v A (A+B) D * y := by
        simpa only [mul_assoc] using
          congrArg (fun z => x^n * (y^n * (z * y))) (px A B D)
      _ = x^(n+1) * (y^n * tail c u v n 0 A * tail c u v A (A+B) D) * y := by
        rw [push (y^n) x, map_pow, conj_bracket y x]
        change x^n * (x * (y*c)^n) * _ * y = _
        rw [yc, pow_succ]; simp only [A, mul_assoc]
      _ = x^n.succ * (y^n * (tail c u v (n+A) (A+B) (A+D) * y)) := by
        simp only [mul_assoc, tm, Nat.zero_add]
      _ = x^(n+1) * y^(n+1) * tail c u v (n+A) (A+B) ((n+A)+(A+D)) := by
        rw [py, pow_succ y]; simp only [mul_assoc]
      _ = _ := by
        have ha : (n+1).choose 2 = n + A := by simp [A, Nat.choose_succ_succ]
        have hb : (n+1).choose 3 = A + B := by simp [A,B,Nat.choose_succ_succ]
        rw [ha,hb]
        have last : (n+A)+(A+D) = (n+A)+2*(A+B) := by dsimp [D]; omega
        rw [last]

#print axioms hall_power
end HallCollection
