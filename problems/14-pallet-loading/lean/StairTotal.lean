import StairScale
import SampleProgression

/-! The width is triangular. One pure and one mixed height comparison
suffice to evaluate the maximum and hence the unrestricted optimum. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Progression

variable {d g : ℕ}

theorem Scale.triangle (p : Scale d g) :
    Width (width d g) (short d g) (long d g) g (d-1) d := by
  have hp : 0<d-1 := by have := p.large; omega
  have cop : Nat.Coprime (d-1) (d-1+1) := Nat.coprime_self_add_right.mpr (by simp)
  rw [p.step] at cop
  refine ⟨Scale.ha _ _,Scale.hb _ _,p.positive,hp,p.hd,cop,?_,?_,?_⟩
  · have slack : g*(d-1)*long d g+g=width d g := by
      unfold width
      linarith only [congrArg (fun x => g*x) p.ratio]
    have bound : g<long d g := by have := p.shift; have := Scale.ha d g; omega
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (Scale.hb _ _),Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le (Scale.hb _ _)]
      omega
  · rw [width,Nat.mul_div_cancel _ (Scale.ha _ _),mul_comm]
  · intro i j h
    apply (p.left i j h).trans_eq
    unfold columns
    ring

theorem Scale.score (p : Scale d g) :
    wall (board d g) (long d g) (short d g) d (d-1)=(d+2)*(d-1)+1 := by
  have eq : (d+2)*(d-1)+1+(d+1)=height d := by
    unfold height
    linarith only [congrArg (fun x => (d+2)*x) p.step]
  apply le_antisymm
  · apply (wall_le_iff (Scale.hb _ _) (Scale.ha _ _)).mpr
    intro i j fit
    have h := p.right i j fit
    have s : i*d+j*(d-1)+(i+j)≤height d := by
      linarith only [h,congrArg (fun x => j*x) p.step]
    rcases le_or_gt (d+1) (i+j) with high|low
    · omega
    · have small := Nat.mul_le_mul_right d (show i+j≤d by omega)
      have comp := Nat.mul_le_mul_left j (Nat.sub_le d 1)
      unfold height at eq
      linarith only [eq,small,comp,p.hd]
  · have h := (wall_le_iff (a:=long d g) (b:=short d g) (Scale.hb _ _) (Scale.ha _ _)).mp
      (le_refl (wall (board d g) (long d g) (short d g) d (d-1)))
    have e := h d 1 (by simp [board])
    unfold height at eq
    linarith only [e,eq,p.step]

theorem Scale.optimum (p : Scale d g) (n : ℕ) :
    RealPacks (width d g) (board d g) (short d g) (long d g) n ↔
    n≤(d+2)*(d-1)*g+g := by
  rw [p.triangle.exact_count,p.score,
    show g*((d+2)*(d-1)+1)=(d+2)*(d-1)*g+g by ring]

#print axioms Scale.triangle
#print axioms Scale.score
#print axioms Scale.optimum
end PalletLoading.Support.Sampling.Profile.Stairs
