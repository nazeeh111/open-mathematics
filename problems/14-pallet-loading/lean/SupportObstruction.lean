import SupportGap
import PhaseCounts
import ThreeSquares

/-! Geometry rules out the count still allowed by every probe.
This is the short-side-three example 24 by 22 from the pallet project's
verification notes. It illustrates a limitation of the entire family of
independent changes, not only of a particular finite list of probes. -/

namespace PalletLoading.Support.Gap
open Finset Lines Grids Phases

variable {Z : Fin 35 → Box}

/-- Work with the three missing cells themselves, without unfolding the
board or its occupied cells when reducing the two finite cardinalities. -/
private theorem residue {S : Finset (ℕ × ℕ)} (size : S.card=3)
    (blocks : upperBlock 24 22 5 ⊆ shadow 5 S ∨ lowerBlock 24 22 5 ⊆ shadow 5 S) :
    ∀ z ∈ S, z.1%5=4 := by
  have small : (shadow 5 S).card≤3 := card_image_le.trans size.le
  have upper : (upperBlock 24 22 5).card=8 := by
    rw [upperBlock,card_product,axis_card,axis_card]
  have lower : (lowerBlock 24 22 5).card=3 := by
    rw [lowerBlock,card_product,axis_card,axis_card]
  have sub : lowerBlock 24 22 5 ⊆ shadow 5 S :=
    blocks.resolve_left (fun h => absurd (upper.symm.le.trans ((card_le_card h).trans small))
      (by decide))
  have eq := eq_of_subset_of_card_le sub (small.trans lower.symm.le)
  intro z hz
  have h : (z.1%5,z.2%5) ∈ shadow 5 S := mem_image.mpr ⟨z,hz,rfl⟩
  rw [← eq] at h
  have t : 24%5≤z.1%5 := (axis_mem.mp (mem_product.mp h).1).1
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<5))) t

private theorem locations (g : Good Z 24 22 3 5) :
    ∀ z ∈ missing Z 24 22, z.1%5=4 :=
  residue (g.waste (K:=3) (by decide)) (g.blocks (m:=5) (Or.inr rfl) (by decide))

private theorem full_line : Lines.Unique 3 5 22 4 2 :=
  ⟨by decide,fun _ _ _ => by omega⟩

/-- A clean sample modulo five meets each tile of width five once.
Its five full columns have four such tiles each. -/
private theorem total_three (g : Good Z 24 22 3 5) : total Z 3=15 := by
  have free : Misses Prod.fst (missing Z 24 22) 5 0 := by
    intro z hz
    have := locations g z hz
    omega
  have f := g.count_full (by decide) full_line free (Or.inr rfl) (by decide)
  have five : (res 5 0 (axis 0 24)).card=5 := by
    have c := residue_count (by decide : 0<5) 24
    rw [if_pos (by decide : 0<24%5)] at c
    omega
  rw [five,if_pos rfl] at f
  have := g.tile_total (by decide)
  omega

/-- For each of the two indicated samples modulo three, seven columns
are full. Their counts of width-three tiles leave exactly one for the
remaining column. It must then have at least two vacant cells. -/
private theorem forced (g : Good Z 24 22 3 5) (x : ℕ) (hx : x<24)
    (only : ∀ y : ℕ, y<24 → y%3=x%3 → y%5=4 → y=x) :
    2 ≤ holes (missing Z 24 22) x := by
  let R := res 3 (x%3) (axis 0 24)
  have inside : x ∈ R := by simp [R,res,axis_mem,hx]
  have sz : R.card=8 := by
    have h := residue_count (Nat.mod_lt x (by decide : 0<3)) 24
    unfold R
    rw [if_neg (show ¬x%3<24%3 by omega)] at h
    omega
  have other (y : ℕ) (hy : y ∈ R.erase x) : Lines.count Z y 3=2 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    obtain ⟨mem,e⟩ := mem_filter.mp h
    have bound : y<24 := by simpa using (axis_mem.mp mem).2
    have clear : ∀ j ∈ axis 0 22, (y,j) ∉ missing Z 24 22 :=
      fun j _ bad => ne (only y bound e (locations g _ bad))
    have line := (g.full mem clear).symm.trans (g.by_width (by decide) y)
    exact (full_line.2 _ _ line).2
  have sum : (∑ y ∈ R, Lines.count Z y 3)=15 :=
    (g.count_total (Nat.mod_lt x (by decide : 0<3))).trans (total_three g)
  rw [← sum_erase_add _ _ inside,sum_congr rfl other,sum_const,nsmul_eq_mul,
    card_erase_of_mem inside,sz] at sum
  have length := Phases.height g (by decide) hx
  omega

theorem no_35 : ¬RealPacks 24 22 3 5 35 := by
  intro h
  obtain ⟨Z,g⟩ := integer_boxes h
  have a := forced g 9 (by decide) (by intro y hy he hf; omega)
  have b := forced g 14 (by decide) (by intro y hy he hf; omega)
  have sum : holes (missing Z 24 22) 9 + holes (missing Z 24 22) 14 ≤
      ∑ _ ∈ missing Z 24 22, 1 := by
    unfold holes
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro z _
    split_ifs <;> omega
  rw [sum_const,nsmul_eq_mul,mul_one,g.waste (K:=3) (by decide)] at sum
  omega

private def pieces : List Box := [⟨0,0,24,10⟩,⟨0,12,3,10⟩,⟨4,10,20,12⟩]

theorem yes_34 : RealPacks 24 22 3 5 34 := by
  have g : Cert 24 22 3 5 3 (34*(3*5)) := by
    apply Samples.list_cert pieces
    · simp [pieces,Aligned]
    · simp [pieces,Within]
    · simp [pieces,List.pairwise_cons,Apart]
  exact g.sound (by decide) (by decide)

theorem exact_count (n : ℕ) : RealPacks 24 22 3 5 n ↔ n≤34 := by
  refine ⟨?_,Samples.restrict yes_34⟩
  intro h
  by_contra bad
  exact no_35 (Samples.restrict h (by omega))

theorem relaxed_count (n : ℕ) :
    (∃ k l, k+l=n ∧ Compatible 24 22 3 5 k l) ↔ n≤35 := by
  constructor
  · rintro ⟨k,l,e,h⟩
    have t := h 24 22 3 5 3 5 1 (by decide) (fun _ _ f => f) (fun _ _ f => f)
      (Or.inl (one_dvd _)) (Or.inl (one_dvd _))
    omega
  · intro h
    by_cases f : n≤34
    · obtain ⟨o,_,g⟩ := compatible (by decide) (by decide) ((exact_count n).mpr f)
      exact ⟨_,_,split o,g⟩
    · exact ⟨20,15,by omega,admitted⟩

theorem incomplete :
    ¬RealPacks 24 22 3 5 35 ∧ ¬∃ p q, verify 24 22 3 5 35 p q=true :=
  ⟨no_35,no_certificate⟩

#print axioms no_35
#print axioms yes_34
#print axioms exact_count
#print axioms relaxed_count
#print axioms incomplete
end PalletLoading.Support.Gap
