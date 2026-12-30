import StairCertified

/-! Explicit binary growth. For each n all six numerical inputs and
the optimum are below 2^(2n+6), whereas a layout at the prescribed
split needs more than 2^n grids. The width is triangular and the
prescribed total is exactly one less than the overall optimum. -/

namespace PalletLoading.Support.Sampling.Profile.Stairs
open AxisChange Progression

private theorem data {d : ℕ} (p : Parameters d 2 1 1) :
    let a := short d 2
    let b := long d 2
    let W := width d 2
    let H := board d 2
    let k := horizontal d 2 1 1
    let l := vertical d 1 1
    0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<4*d^2 ∧ H<4*d^2 ∧
    0<k ∧ 0<l ∧ k+l+1<4*d^2 := by
  have hd := p.large
  have big := Nat.mul_le_mul_right d hd
  have s : short d 2+1=2*d := by unfold short; omega
  have t : long d 2=2*d+1 := by unfold long; omega
  have w : width d 2+2*d=4*d^2 := by
    unfold width
    linarith only [congrArg (fun x => d*x) s]
  have h : board d 2+1=2*d^2+3*d := by
    unfold board
    rw [t]
    linarith only [s]
  have y : vertical d 1 1=d^2+d := by unfold vertical peak; ring
  have x : horizontal d 2 1 1+3=d^2+d := by
    have gap := p.gap
    rw [y,show (2:ℕ)-1=1 by rfl] at gap
    linarith only [gap,congrArg (fun x => (d+2)*x) p.toScale.step]
  dsimp only
  rw [pow_two] at w h x y ⊢
  omega

theorem binary (n : ℕ) :
    let L := 2^(2*n+6)
    ∃ W H a b k l m : ℕ,
      (0<a ∧ a<b ∧ b≤W ∧ b≤H ∧ W<L ∧ H<L ∧ 0<k ∧ 0<l ∧ k+l+1<L) ∧
      FitsInto W b a (W/b*(W/a)) (W/a) (W/b) ∧
      2^n<m ∧ Minimum W H a b k l m ∧
      (∀ K, RealSplit W H a b K l → K≤k) ∧
      (∀ t, RealPacks W H a b t ↔ t≤k+l+1) := by
  let d := 2^(n+2)
  have positive : 0<(2:ℕ)^n := by positivity
  have eq : d=2^n*4 := by unfold d; exact pow_add (2:ℕ) n 2
  have hd : 3≤d := by omega
  have p : Parameters d 2 1 1 :=
    ⟨⟨hd,by decide⟩,by decide,hd,by decide⟩
  have size : (2:ℕ)^(2*n+6)=4*d^2 := by
    rw [show 2*n+6=(n+2)+(n+2)+2 by omega,pow_add,pow_add]
    unfold d
    ring
  dsimp only
  rw [size]
  refine ⟨_,_,_,_,_,_,3*d+2,data p,?_,by omega,p.minimum le_rfl,
    fun _ h => (p.frontier h).1,p.optimum⟩
  have w := p.toScale.triangle
  rw [w.long,w.short]
  intro i j fit
  linarith only [w.support i j fit]

#print axioms binary
end PalletLoading.Support.Sampling.Profile.Stairs
