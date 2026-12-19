import Prophet58.CrossVisits
import Prophet58.ScoreBound

/-! Representation of an arbitrary pair of horizons by their normalized
optimizers and the calibrated functionals on continuous action tests. -/
namespace Prophet58.Crossing
noncomputable section
open Set Threshold Score
set_option maxHeartbeats 1800000

def benchmark (k n : ℕ) (f : ℝ → ℝ) := supply (k-1) (n-k-1) f

structure Optimal (k n : ℕ) (r : ℝ) (f : ℝ → ℝ) : Prop where
  base : Good f
  rising : Monotone f
  concave : ∀ x y z, x+z=2*y → f x + f z ≤ 2*f y
  zero : 0 ≤ f 0
  root : dp f n k = 1
  price : r * benchmark k n f = 1

structure Calibrated (k n : ℕ) (r : ℝ) (R : Sum) : Prop where
  visits : Visits n k R
  mass : ∀ f, Continuous f → R (flat f) = r * benchmark k n f

variable {k n N : ℕ} {r s : ℝ} {f : ℝ → ℝ} {D : Table} {R : Sum}

theorem both (hk : 1 ≤ k) (hn : k < n) :
    ∃ f R, Optimal k n (val k n) f ∧ Calibrated k n (val k n) R := by
  obtain ⟨i,j,rfl,rfl⟩ : ∃ i j, k=i+1 ∧ n=i+j+2 :=
    ⟨k-1,n-k-1,by omega,by omega⟩
  obtain ⟨A⟩ := maximizer i j
  obtain ⟨R,hv,he⟩ := attain i j
  have u := A.root
  rw [matrix,show i+1+(j+1)=i+j+2 by omega] at u
  have b (g : ℝ → ℝ) : benchmark (i+1) (i+j+2) g = supply i j g := by
    rw [benchmark, Nat.add_sub_cancel, show i+j+2-(i+1)-1=j by omega]
  exact ⟨A.f,R,⟨good A,A.mono,A.concave,A.nn,u,by rw [b,Score.identity A]⟩,
    hv,fun g c => by rw [he g c,b]⟩

def defect (D : Table) (g : ℝ → ℝ) : Test :=
  fun i j p => line D i j p - g p

def residual (k n N : ℕ) (r s : ℝ) (f g : ℝ → ℝ) : ℝ :=
  benchmark k N g * (r-s) + r*(benchmark k n f - benchmark k N g)

theorem regular_defect (D : Table) {g : ℝ → ℝ} (hg : Continuous g) :
    Regular (defect D g) := by
  intro i j
  unfold defect line mix
  fun_prop

theorem defect_eq (o : Optimal k n r f) (v : Calibrated k N s R)
    (hl : ∀ i, D i 0 = 0) (hr : ∀ j, D 0 j = 0) (hu : D N k = dp f n k)
    {g : ℝ → ℝ} (hg : Continuous g) :
    R (defect D g) = residual k n N r s f g := by
  have a : Regular (line D) := by
    intro i j
    unfold line mix
    fun_prop
  have b : Regular (flat g) := fun _ _ => hg
  have e := v.visits.sub a b
  rw [v.visits.line D hl hr, v.mass g hg, hu, o.root] at e
  change R (defect D g) = 1-s*benchmark k N g at e
  rw [e,residual]
  linarith only [o.price]

theorem reward_attained (o : Optimal k n r f) (v : Calibrated k n r R) :
    R (defect (dp f) f) = 0 := by
  rw [defect_eq o v (slot_zero f) (time_zero f) rfl o.base.cont]
  unfold residual
  ring

end
end Prophet58.Crossing
