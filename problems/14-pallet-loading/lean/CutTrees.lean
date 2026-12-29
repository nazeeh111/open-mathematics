import CutSeparation

/-! Connections to the pre-existing recursive-chain predicate. Its
inductive definition also permits a gap identical to its parent. A
nonempty gap of that kind replaces the parent without losing capacity.
Thus no extra side condition on the input tree is needed. -/

namespace PalletLoading.Cuts
open Chains Grids Finset

variable {b W H n l : ℕ}

theorem first_subset (p : FirstOrder W H b n) : Enlarged W H b n := by
  suffices embed : ∀ {w h : ℝ} {c : ℕ}, Pattern b false w h c → Pattern b true w h c from
    embed p
  intro w h c z
  induction z with
  | empty x y => exact .empty x y
  | single f => exact .single f
  | next _ _ left right => exact .next left right
  | above _ _ bottom top => exact .above bottom top
  | wheel _ _ _ _ _ a d e f g => exact .wheel a d e f g
  | chain no _ => contradiction

private theorem uncut (s : Side b) {u v : ℕ}
    (shape : u=3 ∧ v=b ∨ u=b ∧ v=3) (hw : u∣W) (hv : v∣H)
    (enough : n*(3*b)≤W*H) : Pattern b true (W:ℝ) (H:ℝ) n := by
  obtain ⟨i,ei⟩ := hw
  obtain ⟨j,ej⟩ := hv
  have size : n≤i*j := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0<3) s.pos)
    refine enough.trans_eq ?_
    rw [ei,ej]
    rcases shape with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> ring
  have box := Pattern.grid (extra:=true) u v i j shape
  rw [mul_comm i u,mul_comm j v,← ei,← ej] at box
  exact box.cast.restrict size

private theorem full_gap (D : Layout W H l) (s : Side b) (m : Fin l → ℕ)
    (fits : ∀ j, m j*(3*b)≤area (D.gap j))
    (budget : n*(3*b)+(∑ j, area (D.gap j))≤W*H+(∑ j, m j)*(3*b))
    (i : Fin l) (pos : 0<m i) (cover : W*H≤area (D.gap i)) :
    (D.gap i).w=W ∧ (D.gap i).h=H ∧ n≤m i := by
  have tile := Nat.mul_pos (by decide : 0<3) s.pos
  have hi := (Nat.mul_pos pos tile).trans_le (fits i)
  have fit := D.within (.inr i)
  change (D.gap i).x+(D.gap i).w≤W ∧ (D.gap i).y+(D.gap i).h≤H at fit
  have wx : (D.gap i).w≤W := by omega
  have hy : (D.gap i).h≤H := by omega
  have size := hi.trans_le (Nat.mul_le_mul wx hy)
  have ex := Nat.le_of_mul_le_mul_right (cover.trans (Nat.mul_le_mul_left _ hy))
    (Nat.pos_of_mul_pos_left size)
  have ey := Nat.le_of_mul_le_mul_left (cover.trans (Nat.mul_le_mul_right _ wx))
    (Nat.pos_of_mul_pos_right size)
  refine ⟨le_antisymm wx ex,le_antisymm hy ey,Nat.le_of_mul_le_mul_right ?_ tile⟩
  let loss := fun j => area (D.gap j)-m j*(3*b)
  have total : (∑ j, loss j)+(∑ j, m j)*(3*b)=∑ j, area (D.gap j) := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl (fun j _ => Nat.sub_add_cancel (fits j))
  have single : loss i≤∑ j, loss j :=
    single_le_sum (fun j _ => Nat.zero_le (loss j)) (mem_univ i)
  change area (D.gap i)-m i*(3*b) ≤ ∑ j, loss j at single
  omega

/-- Every finite tree of the original geometry module belongs to the
enlarged class. A whole-parent gap is suppressed by induction. -/
theorem tree_subset (s : Side b) (p : Tree 3 b W H n) : Enlarged W H b n := by
  unfold Enlarged
  induction p with
  | empty => exact .empty (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | @flat W H n ok enough =>
    change (3∣W ∧ b∣H) ∨ (b∣W ∧ 3∣H) at ok
    rcases ok with ⟨a,c⟩|⟨a,c⟩
    · exact uncut s (Or.inl ⟨rfl,rfl⟩) a c enough
    · exact uncut s (Or.inr ⟨rfl,rfl⟩) a c enough
  | @chain W H l n D ok m child budget ih =>
    have packs (j : Fin l) := (child j).sound (by decide) s.pos
    have fits (j : Fin l) : m j*(3*b)≤area (D.gap j) := by
      have := Regions.upper (packs j) s.pos
      unfold area
      omega
    by_cases proper : ∀ j, 0<m j → area (D.gap j)<W*H
    · refine .chain rfl (.make D ok m packs ?_ budget)
      intro j hj
      exact ⟨(Nat.mul_pos hj (Nat.mul_pos (by decide) s.pos)).trans_le (fits j),proper j hj⟩
    push_neg at proper
    obtain ⟨i,positive,large⟩ := proper
    obtain ⟨wx,hy,bound⟩ := full_gap D s m fits budget i positive large
    have t := ih i
    rw [wx,hy] at t
    exact t.restrict bound

theorem tree_upper {r J : ℕ} (s : Side b) (mod3 : r%3=2) (small : r≤b-2)
    (p : Tree 3 b (3*J*b+1) (3*b+r) n) : n≤J*(3*b+r) :=
  Pattern.upper s mod3 small (tree_subset s p)

#print axioms first_subset
#print axioms tree_subset
#print axioms tree_upper
end PalletLoading.Cuts
