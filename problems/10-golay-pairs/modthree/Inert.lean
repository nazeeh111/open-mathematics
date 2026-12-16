import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! A zero autocorrelation sum over a field with anisotropic two-square
form forces the first coefficients to vanish. The proof integrates
each input once and uses second differences of ordinary lags. -/
namespace InertPrime
open Finset
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {x y : ℕ → K}

def bound (n : ℕ) (x : ℕ → K) := ∀ i, n ≤ i → x i=0

def c (n : ℕ) (x : ℕ → K) (k : ℕ) := ∑ i ∈ range n, x i*x (i+k)
def tail (n : ℕ) (x : ℕ → K) (i : ℕ) := ∑ j ∈ range n, x (i+j)
def antideriv (n : ℕ) (x : ℕ → K) (i : ℕ) := tail n x (i+1)

lemma tend (h : bound n x) (i : ℕ) (e : n ≤ i) : tail n x i = 0 := by
  apply sum_eq_zero
  intro j _
  exact h _ (by omega)

lemma trel (h : bound n x) (i : ℕ) : tail n x i = tail n x (i+1)+x i := by
  let f (j : ℕ) := x (i+j)
  have he:=(sum_range_succ f n).symm.trans (sum_range_succ' f n)
  rw [show f n=0 from h _ (by omega),add_zero] at he
  unfold tail
  refine he.trans (congrArg (fun r => r+x i) ?_)
  apply sum_congr rfl
  intro j _
  unfold f
  rw [show i+(j+1)=i+1+j by omega]

lemma energy (h : bound n x) :
    tail n x 0 ^ 2 = 2 * ∑ k ∈ range n, c n x k - c n x 0 := by
  unfold c
  rw [sum_comm, mul_sum, ←sum_sub_distrib]
  have hsum : (∑ i ∈ range n, (tail n x i ^ 2-tail n x (i+1)^2)) =
               tail n x 0 ^ 2 := by
    rw [sum_range_sub' (fun i => tail n x i ^ 2),tend h n le_rfl]
    ring
  rw [←hsum]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,show (∑ j ∈ range n, x (i+j))=tail n x i by rfl,trel h i]
  ring

lemma zero_total (an : ∀ u v : K, u^2+v^2=0 → u=0 ∧ v=0)
    (hx : bound n x) (hy : bound n y)
    (g : ∀ k, c n x k+c n y k=0) :
    tail n x 0=0 ∧ tail n y 0=0 := by
  apply an
  rw [energy hx,energy hy, sub_add_sub_comm, ←mul_add, ←sum_add_distrib]
  simp [g]

lemma c_shift (h : bound n x) (s : tail n x 0=0) (k : ℕ) :
    c n (tail n x) k = c n (antideriv n x) k := by
  let f (i : ℕ) := tail n x i * tail n x (i+k)
  have he := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
  simp only [f,tend h n le_rfl,s,zero_mul,add_zero,
    show ∀ j, j+1+k=j+k+1 from by intro j;omega] at he
  exact he

theorem second (h : bound n x) (s : tail n x 0=0) (k : ℕ) :
    c n x (k+1) = 2 * c n (antideriv n x) (k+1)
        - c n (antideriv n x) k - c n (antideriv n x) (k+2) := by
  rw [←c_shift h s (k+2)]
  have add (a : K) : 2*a=a+a := by ring
  rw [add]
  have eq : c n x (k+1) =
     c n (tail n x) (k+1)+c n (antideriv n x) (k+1)
        - c n (antideriv n x) k - c n (tail n x) (k+2) := by
    unfold c antideriv
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [show i+(k+1)=i+k+1 by omega,show i+(k+2)=i+k+1+1 by omega,
        trel h i,trel h (i+k+1)]
    ring
  rw [eq,c_shift h s (k+1)]

lemma vanish (h : bound n x) (k : ℕ) (big : n ≤ k) : c n x k=0 := by
  apply sum_eq_zero
  intro i _
  rw [h (i+k) (by omega),mul_zero]

theorem integrate (an : ∀ u v : K, u^2+v^2=0 → u=0 ∧ v=0)
    (hx : bound (n+1) x) (hy : bound (n+1) y)
    (g : ∀ k, c (n+1) x k+c (n+1) y k=0) :
    ∀ k, c n (antideriv (n+1) x) k+c n (antideriv (n+1) y) k=0 := by
  obtain ⟨ax,ay⟩:=zero_total an hx hy g
  let u:=antideriv (n+1) x
  let v:=antideriv (n+1) y
  have ub : bound n u := fun i hi => tend hx (i+1) (by omega)
  have vb : bound n v := fun i hi => tend hy (i+1) (by omega)
  let q (k : ℕ):=c n u k+c n v k
  have down (k : ℕ) : q k = 2*q (k+1)-q (k+2) := by
    have smaller {w : ℕ → K} (hw : bound n w) (j : ℕ) :
        c (n+1) w j=c n w j := by
      simp only [c,sum_range_succ,hw n le_rfl,zero_mul,add_zero]
    have eq:=g (k+1)
    rw [second hx ax,second hy ay] at eq
    rw [smaller ub,smaller ub,smaller ub,smaller vb,smaller vb,smaller vb] at eq
    unfold q
    apply sub_eq_zero.mp
    calc
      _ = -( (2*c n u (k+1) - c n u k - c n u (k+2))
          + (2*c n v (k+1) - c n v k - c n v (k+2)) ) := by ring
      _ = 0 := by rw [eq,neg_zero]
  have descend (r : ℕ) : ∀ k, n ≤ k+r → q k=0 := by
    induction r with
    | zero =>
      intro k hk
      unfold q
      rw [vanish ub k (by omega),vanish vb k (by omega),add_zero]
    | succ r ih =>
      intro k hk
      rw [down,ih (k+1) (by omega),ih (k+2) (by omega),mul_zero,sub_zero]
  exact fun k=>descend n k (by omega)

theorem first_zero (an : ∀ u v : K, u^2+v^2=0 → u=0 ∧ v=0)
    (hx : bound n x) (hy : bound n y)
    (g : ∀ k, c n x k+c n y k=0) : x 0=0 := by
  induction n generalizing x y with
  | zero => exact hx 0 le_rfl
  | succ n ih =>
    have tt:=(zero_total an hx hy g).1
    have z:=ih (x:=antideriv (n+1) x) (y:=antideriv (n+1) y) (fun _ hi=>tend hx _ (by omega))
      (fun _ hi=>tend hy _ (by omega)) (integrate an hx hy g)
    rw [trel hx 0,show tail (n+1) x (0+1)=0 from z,zero_add] at tt
    exact tt

#print axioms first_zero
end
end InertPrime
