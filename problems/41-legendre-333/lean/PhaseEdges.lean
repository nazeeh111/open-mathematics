import TripLag

/-! Cyclic rotations of the three triple words. The product of their
three Fourier projections detects unequal successive changes. -/
namespace Legendre.Trip.Phase
open Finset Eis
open AddMonoidAlgebra (single)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def phase (u : M) : I := if u=0 then 1 else if u=1 then rho else rho^2

theorem phase_sub : ∀ x y : M, phase (y-x)=conjugate (phase x)*phase y := by decide

def Rate (x : R) (k : M) : Prop := ∀ j : C, x (10*j)=phase k*x j

def Rates (a : SignWord) (i j k : M) : Prop :=
  Rate (part a 0) i ∧ Rate (part a 1) j ∧ Rate (part a (-1)) k

theorem rate_zero (k : M) : Rate 0 k := by intro i; simp

theorem rate_prod {x y : R} {i j : M} (hx : Rate x i) (hy : Rate y j) :
    Rate (adj x * y) (j-i) := by
  intro s
  rw [val_prod,val_prod,mul_sum,phase_sub]
  obtain ⟨u,hu⟩ := unitMod (show Nat.Prime 37 by decide) (10:C) (by decide)
  symm
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ ?_
  intro t
  change _ = conjugate (x ((u:C)*t))*y ((u:C)*t+10*s)
  rw [hu,← mul_add,hx,hy,map_mul]
  ring

def twist : R := single 0 ((rho:I)^2)

theorem twist_val (x : R) (j : C) : (twist*x) j=(rho:I)^2*x j := by
  rw [twist,AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]

theorem twist_inj (x y : R) (h : twist*x=twist*y) : x=y := by
  apply Finsupp.ext
  intro j
  have v := congrArg (fun f : R => f j) h
  dsimp only at v
  rw [twist_val,twist_val] at v
  have w := congrArg (fun u : I => rho*u) v
  have a : (rho:I)*rho^2=1 := by rw [← pow_succ',cube]
  simpa only [← mul_assoc,a,one_mul] using w

theorem twist_rate {x : R} {i : M} (h : Rate x i) : Rate (twist*x) i := by
  intro j
  rw [twist_val,twist_val,h j,mul_left_comm]

def choose (k : M) (x : R) : R :=
  encode (fun s => x s + phase (-k)*x (10*s) + phase k*x (10*(10*s)))

theorem choose_add (k : M) (x y : R) :
    choose k (x+y)=choose k x + choose k y := by
  ext i : 1
  simp only [choose,encode_apply,coeff_add]
  ring

theorem choose_neg (k : M) (x : R) :
    choose k (-x) = -choose k x := by
  ext i : 1
  simp only [choose,encode_apply,coeff_neg]
  ring

theorem delta : ∀ k m : M,
    1 + phase (-k)*phase m + phase k*(phase m*phase m) =
      if k=m then 3 else 0 := by decide

theorem rate_choose {x : R} {k : M} (t : M) (h : Rate x k) :
    choose t x = if t=k then 3*x else 0 := by
  ext s : 1
  rw [choose,encode_apply,h (10*s),h s]
  calc
    _ = (1 + phase (-t)*phase k + phase t*(phase k*phase k)) * x s := by ring
    _ = _ := by
      rw [delta]
      split <;> simp

def test (x : R) := choose 0 x * choose 1 x * choose 2 x

theorem test_neg (x : R) : test (-x) = -test x := by
  rw [test,test,choose_neg,choose_neg,choose_neg]
  ring

theorem degenerate {x y z : R} {k : M}
    (hx : Rate x k) (hy : Rate y k) (hz : Rate z k) :
    test (x+y+z)=0 := by
  unfold test
  simp only [choose_add,rate_choose _ hx,rate_choose _ hy,rate_choose _ hz]
  by_cases h : (0:M)=k
  · subst k; simp
  · simp [h]

theorem three {x y z : R} {i j k : M}
    (hx : Rate x i) (hy : Rate y j) (hz : Rate z k)
    (u : i ≠ j ∧ j ≠ k ∧ k ≠ i) :
    test (x+y+z)=27*(x*y*z) := by
  have h : ∀ a b c : M, (a ≠ b ∧ b ≠ c ∧ c ≠ a) →
      (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨
      (a=1 ∧ b=0 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨
      (a=2 ∧ b=0 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by decide
  unfold test
  simp only [choose_add,rate_choose _ hx,rate_choose _ hy,rate_choose _ hz]
  rcases h i j k u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [show (1:M)≠2 by decide, show (2:M)≠1 by decide,
      show (0:M)≠2 by decide, show (2:M)≠0 by decide] <;> ring

def edges (a : SignWord) : R :=
  adj (part a 0)*part a 1 + twist*(adj (part a 1)*part a (-1))
    + adj (part a (-1))*part a 0

theorem edges_neg {a b : SignWord} (h : Full a b) : edges a= -edges b := by
  ext s : 1
  simp only [edges,coeff_add,coeff_neg,twist_val]
  exact eq_neg_of_add_eq_zero_left (full_edge h s)

end
end Legendre.Trip.Phase
