import SampleTable

/-! Find two points whose weighted sum lies on the prescribed ray.
The coordinates d and e measure signed distance across and along the
ray, respectively. The hypothesis says that every linear form has
a nonnegative value at some point. -/

namespace PalletLoading.Support.Sampling.Profile.Three
open Finset

variable {ι : Type} (S : Finset ι) (d e : ι → ℤ)

/-- A large integer multiplier enforces a strict preference for
the first comparison, with the second used to break ties. -/
private theorem prefer (x y L : ℤ) (pos : 0<L) (bounded : y<L)
    (h : 0≤L*x+y) : 0≤x ∧ (x=0 → 0≤y) := by
  constructor
  · apply le_of_not_gt
    intro bad
    have g := mul_le_mul_of_nonneg_left (show x≤-1 by omega) pos.le
    omega
  · intro z
    simp [z] at h
    exact h

theorem pair (supports : ∀ m n : ℤ, ∃ i ∈ S, 0≤m*d i+n*e i) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ M N : ℕ, 0<M+N ∧
      (M:ℤ)*d i+(N:ℤ)*d j=0 ∧ 0≤(M:ℤ)*e i+(N:ℤ)*e j := by
  classical
  have ne : S.Nonempty := by
    obtain ⟨i,hi,_⟩ := supports 0 0
    exact ⟨i,hi⟩
  let T := S.filter fun i => 0<d i
  by_cases full : T.Nonempty
  · obtain ⟨i,hi,best⟩ := exists_max_image T (fun i => (e i:ℝ)/(d i:ℝ)) full
    obtain ⟨mem,pos⟩ := mem_filter.mp hi
    obtain ⟨z,_,min⟩ := exists_min_image S d ne
    let L := max 0 (-d z)+1
    have big : 0<L := by unfold L; omega
    obtain ⟨j,hj,g⟩ := supports (-(L*e i)-1) (L*d i)
    have bound : -d j<L := by
      have := min j hj
      unfold L
      omega
    have h : 0≤L*(e j*d i-e i*d j)+(-d j) := by linarith only [g]
    obtain ⟨cross,tie⟩ := prefer _ _ _ big bound h
    have small : d j≤0 := by
      apply le_of_not_gt
      intro p
      have a : (0:ℝ)<d i := by exact_mod_cast pos
      have b : (0:ℝ)<d j := by exact_mod_cast p
      have test := best j (mem_filter.mpr ⟨hj,p⟩)
      have le : e j*d i≤e i*d j := by exact_mod_cast (div_le_div_iff₀ b a).mp test
      have := tie (by omega)
      omega
    refine ⟨i,mem,j,hj,(-d j).toNat,(d i).toNat,?_,?_,?_⟩
    · omega
    · rw [Int.toNat_of_nonneg (by omega : 0≤-d j),Int.toNat_of_nonneg pos.le]
      ring
    · rw [Int.toNat_of_nonneg (by omega : 0≤-d j),Int.toNat_of_nonneg pos.le]
      linarith only [cross]
  · obtain ⟨z,_,maximal⟩ := exists_max_image S e ne
    let L := max 0 (e z)+1
    have big : 0<L := by unfold L; omega
    obtain ⟨i,hi,g⟩ := supports L 1
    rw [one_mul] at g
    have bound : e i<L := by
      have := maximal i hi
      unfold L
      omega
    obtain ⟨side,tie⟩ := prefer _ _ _ big bound g
    have zero : d i=0 := le_antisymm (le_of_not_gt
      (fun p => full ⟨i,mem_filter.mpr ⟨hi,p⟩⟩)) side
    exact ⟨i,hi,i,hi,1,0,by decide,by simp [zero],by simpa using tie zero⟩

#print axioms pair
end PalletLoading.Support.Sampling.Profile.Three
