import CutPrograms

namespace PalletLoading.Cuts
open PalletLoading PalletLoading.Cuts PalletLoading.Chains

private def edge (x y : ℕ) (i : Fin 2) := if i.val = 0 then x else y

private theorem ordered {x y : ℕ} (e : x ≤ y) : Monotone (edge x y) := by
  intro i j le
  unfold edge
  split_ifs <;> omega

private def special : Layout 71 40 1 where
  p := edge 0 57
  q := edge 14 71
  z := edge 0 7
  w := edge 33 40
  p_zero := rfl
  z_zero := rfl
  q_last := rfl
  w_last := rfl
  pm := ordered (by decide)
  qm := ordered (by decide)
  zm := ordered (by decide)
  wm := ordered (by decide)
  pq := by decide
  zw := by decide
  sign := by decide

theorem interiorWitness :
    Enlarged 71 40 7 135 ∧ RealPacks 71 40 3 7 135 ∧
    ¬ Enlarged (special.gap 0).w (special.gap 0).h 7 53 := by
  have gap : (special.gap 0).w=43 ∧ (special.gap 0).h=26 := ⟨rfl,rfl⟩
  have okay : special.Divisibility 3 7 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  have leaf : ChainLeaf 7 71 40 135 := by
    refine .make special (.inl okay) (fun _ => 53) ?_ ?_ ?_
    · intro i
      have eq : i=0 := Subsingleton.elim i 0
      rw [eq,gap.1,gap.2]
      exact (example43 53).2.2.mpr le_rfl
    · intro i _
      have eq : i=0 := Subsingleton.elim i 0
      rw [eq]
      decide
    · simp only [Fin.sum_univ_one]
      decide
  refine ⟨Pattern.chain rfl leaf, leaf.sound ⟨by decide,by decide⟩,?_⟩
  rw [gap.1,gap.2,(example43 53).2.1]
  decide

theorem collapsed :
    Pattern 7 false (15:ℝ) (15:ℝ) 3 ∧ Pattern 7 false (15:ℕ) (15:ℕ) 3 := by
  have sw : Pattern 7 false (1/2:ℝ) (15/2:ℝ) 0 := .empty (by norm_num) (by norm_num)
  have nw : Pattern 7 false (15/2:ℝ) (15-15/2:ℝ) 1 := .single (.inl (by norm_num))
  have se : Pattern 7 false (15-1/2:ℝ) (1/2:ℝ) 0 := .empty (by norm_num) (by norm_num)
  have ne : Pattern 7 false (15-15/2:ℝ) (15-1/2:ℝ) 1 := .single (.inr (by norm_num))
  have mid : Pattern 7 false (15/2-1/2:ℝ) (15/2-1/2:ℝ) 1 := .single (.inl (by norm_num))
  have cut := (Pattern.five_cut sw nw se ne mid).2.2.2.2.2.2
  have fit : Pattern 7 false ((15:ℕ):ℝ) ((15:ℕ):ℝ) 3 := by
    norm_num
    exact cut
  refine ⟨cut,fit.round⟩

theorem shifts :
    Pattern.extent (-9/4) (1/2) = 1 ∧ Pattern.extent 0 (1/2) = 0 ∧
    Pattern.extent (1/2) (15-1/2) = 15 := by
  norm_num [Pattern.extent]
  decide

theorem deceptiveGap :
    13*(3*7)≤23*12 ∧ ¬ RealPacks 23 12 3 7 13 ∧ RealPacks 23 12 3 7 12 := by
  have s : Side 7 := ⟨by decide,by decide⟩
  refine ⟨by decide,?_,?_⟩
  · intro p
    have t := bar_cost (D:=3) s p (by decide)
    exact (by decide : ¬ Lines.bar 23 12 7 ≤ 3) t
  · have small : Pattern 7 false (21:ℕ) (12:ℕ) 12 :=
      Pattern.grid 7 3 3 4 (Or.inr ⟨rfl,rfl⟩)
    have tall : Pattern 7 false (23:ℕ) (12:ℕ) 12 :=
      Pattern.next small (Pattern.empty (W:=2) (by decide) (by decide))
    exact tall.cast.sound s

#print axioms deceptiveGap
#print axioms interiorWitness
#print axioms collapsed
#print axioms shifts
end PalletLoading.Cuts
