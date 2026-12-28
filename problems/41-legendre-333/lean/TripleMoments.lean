import Modular

/-!
The contribution of two sign triples to the lag equations. The uniform
term may be nonzero modulo three. Only its variation vanishes when the
projected array is invariant.
-/
namespace Legendre.TripleMoments
open Finset
abbrev I := ZMod 333
abbrev P := ZMod 111
abbrev F := ZMod 3
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def tr (x y z : ℤ) : ℤ := x+y+z
def shift (x y z : ℤ) : F := ↑(tr x y z * (y-z))
def baseline (p q : ℤ) : ℤ :=
  if p=3 ∨ p= -3 ∨ q=3 ∨ q= -3 then p*q / 3 else 0

/-- Local formulas for the two relevant depth shifts. All six
signs are independent. -/
theorem local_formula {a b c x y z : ℤ}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hz : z=1 ∨ z= -1) :
    (↑(a*x+b*y+c*z):F) = ↑(baseline (tr a b c) (tr x y z)) -
      (↑(tr a b c * tr x y z):F)*(shift x y z-shift a b c)^2 ∧
    (↑(a*y+b*z+c*x):F) = ↑(baseline (tr a b c) (tr x y z)) -
      (↑(tr a b c * tr x y z):F)*(shift x y z-shift a b c-1)^2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    decide

theorem at_zero : (univ.filter fun i : I => p111 i=0) = {0,111,222} := by
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  revert i
  decide +kernel

theorem fiber (f : I → ℤ) (i : I) :
    project p111 f (p111 i) = f i + f (i+111) + f (i+222) := by
  calc
    _ = ∑ j : I, if p111 (i+j) = p111 i then f (i+j) else 0 :=
      (Equiv.sum_comp (Equiv.addLeft i)
        (fun x => if p111 x=p111 i then f x else (0:ℤ))).symm
    _ = ∑ j ∈ (univ.filter fun j : I => p111 j=0), f (i+j) := by
      simp [sum_filter]
    _ = _ := by
      rw [at_zero,sum_insert (by decide),sum_insert (by decide),sum_singleton,
          add_zero,add_assoc]

def depth (x : I → ℤ) (i : I) : F := shift (x i) (x (i+111)) (x (i+222))
def level (x : I → ℤ) (i : I) : ℤ := project p111 x (p111 i)
def actual (x : I → ℤ) (s : I) (i : P) : ℤ :=
  project p111 (fun j => x j*x (j+s)) i

def obs (x : I → ℤ) (i s : I) (k : F) : F :=
  (↑(level x i * level x (i+s)):F)*(depth x (i+s)-depth x i-k)^2

theorem local_score {x : I → ℤ} (hx : ∀ i, x i=1 ∨ x i= -1) (i s : I) :
    (↑(actual x s (p111 i)):F) =
        ↑(baseline (level x i) (level x (i+s))) - obs x i s 0 ∧
    (↑(actual x (s+111) (p111 i)):F) =
        ↑(baseline (level x i) (level x (i+s))) - obs x i s 1 := by
  have z := local_formula (hx i) (hx (i+111)) (hx (i+222)) (hx (i+s))
    (hx (i+s+111)) (hx (i+s+222))
  have f : i+111+(s+111) = i+s+222 := by
    rw [show (222:I)=111+111 by decide]
    ring
  have g : i+222+(s+111) = i+s := by
    rw [show i+222+(s+111)=i+s+(222+111) by ring,
        show (222:I)+111=0 by decide,add_zero]
  simp only [actual,fiber,obs,level,depth,sub_zero,f,g,add_right_comm i 111 s,
    add_right_comm i 222 s,← add_assoc i s 111]
  exact z

def moment (x : I → ℤ) (r : P → I) (s : I) (d : ℕ) : F :=
  ∑ j, let i := r j
       (↑(level x i * level x (i+s)):F)*(depth x (i+s)-depth x i)^d

theorem actual_sum (x : I → ℤ) (s : I) (r : P → I) (e : Equiv.Perm P)
    (er : ∀ j, p111 (r j)=e j) :
    (∑ j : P, (↑(actual x s (p111 (r j))):F)) = ↑(corr x s) := by
  simp only [er, ← Int.cast_sum]
  rw [Equiv.sum_comp e (actual x s)]
  exact congrArg (fun y : ℤ => (y:F)) (project_sum p111 (fun i => x i*x (i+s)))

theorem levels {x : I → ℤ} (p : Fixed (project p111 x) 10) (i : I) :
    level x (10*i) = level x i := by
  have e : p111 (10*i) = 10*p111 i := by
    change cut111 (10*i) = 10 * cut111 i
    rw [map_mul,map_ofNat]
  exact (congrArg (project p111 x) e).trans (p (p111 i))

def move (r : P → I) (j : P) := 10*r j
def spin : Equiv.Perm P where
  toFun j := 10*j
  invFun j := 100*j
  left_inv j := by
    change (100:P) * (10*j) = j
    rw [← mul_assoc, show (100:P)*10=1 by decide,one_mul]
  right_inv j := by
    change (10:P) * (100*j) = j
    rw [← mul_assoc, show (10:P)*100=1 by decide,one_mul]

theorem tests {x : I → ℤ} (hx : ∀ i, x i=1 ∨ x i= -1)
    (p : Fixed (project p111 x) 10)
    (hc : ∀ s, (↑(corr x (10*s)):F) = ↑(corr x s))
    (r : P → I) (hr : ∀ j, p111 (r j)=j) (s : I) :
    moment x (move r) (10*s) 1 = moment x r s 1 ∧
    moment x (move r) (10*s) 2 = moment x r s 2 := by
  have hm : ∀ j, p111 (move r j)=spin j := by
    intro j
    change cut111 (10*r j) = 10*j
    rw [map_mul,map_ofNat]
    exact congrArg ((10:P)*·) (hr j)
  have equal (k : I) :
      (∑ j, (↑(actual x (10*k) (p111 (move r j))):F)) =
      (∑ j, (↑(actual x k (p111 (r j))):F)) := by
    rw [actual_sum x _ _ spin hm,actual_sum x _ _ (Equiv.refl P) hr,hc]
  have m2 : moment x (move r) (10*s) 2 = moment x r s 2 := by
    apply sub_eq_zero.mp
    calc
      _ = (∑ j, (↑(actual x s (p111 (r j))):F)) -
          (∑ j, (↑(actual x (10*s) (p111 (move r j))):F)) := by
        unfold moment
        rw [← sum_sub_distrib,← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        rw [(local_score hx _ _).1,(local_score hx _ _).1]
        simp only [obs,move,← mul_add,levels p,sub_zero]
        ring
      _ = 0 := by rw [equal,sub_self]
  have m1 : (2:F) * (moment x (move r) (10*s) 1 - moment x r s 1) = 0 := by
    calc
      _ = (∑ j, (↑(actual x (10*s+111) (p111 (move r j))):F)) -
          (∑ j, (↑(actual x (s+111) (p111 (r j))):F)) +
           (moment x (move r) (10*s) 2 - moment x r s 2) := by
        unfold moment
        simp only [← sum_sub_distrib,← sum_add_distrib,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [(local_score hx _ _).2,(local_score hx _ _).2]
        simp only [obs,move,← mul_add,levels p]
        ring
      _ = 0 := by
        have eq := equal (s+111)
        rw [mul_add,show (10:I)*111=111 by decide] at eq
        rw [eq,m2,sub_self,sub_self,add_zero]
  have injective : ∀ z : F, 2*z=0 → z=0 := by decide
  exact ⟨sub_eq_zero.mp (injective _ m1),m2⟩

end Legendre.TripleMoments
