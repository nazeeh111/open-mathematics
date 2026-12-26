import Prophet58.DilationComplete

/-! Splice the new estimate and the stronger coefficient already
available on the tail. The limiting ratio is the tail infimum. -/
namespace Prophet58.IID
noncomputable section
open Dilation Real Filter Topology
variable {k n : ℕ}

theorem before_limit (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n)
    {m : ℕ} (l : n ≤ m) :
    ratioInf k m + (Bulk.bonus k n - Bulk.bonus k m)/50 ≤ ratioInf k n := by
  induction m, l using Nat.le_induction with
  | base => simp
  | succ j e ih =>
    have t := ht.trans e
    have s := gain_iff.mp (Dilation.step hk t (a.advance e))
    linarith only [ih,Bulk.increment_bound hk t,s]

theorem rescaled_limit (hk : 1 ≤ k) (ht : k ≤ n) (a : Dates k n) :
    let m := max n 129999
    let L := ⨅ i : ℕ, ratioInf k (m+i)
    StrictAnti (fun i : ℕ => ratioInf k (n+i)) ∧
    Tendsto (ratioInf k) atTop (𝓝 L) ∧
    L + (Bulk.bonus k n + 19*Bulk.bonus k m)/50 < ratioInf k n := by
  have u : n ≤ max n 129999 := le_max_left _ _
  have t := before_limit hk ht a u
  obtain ⟨_,g,v⟩ := long_limit hk (ht.trans u) (by omega)
  refine ⟨?_,g,?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro i
    have y := Nat.le_add_right n i
    exact (Dilation.step hk (ht.trans y) (a.advance y)).strict hk (ht.trans y)
  dsimp only
  linarith only [v,t]

end
end Prophet58.IID
