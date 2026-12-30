import PCOverlap

/-!
In the opposite direction, a successful overlap is a binary equation
on the discrepancies in any central lift of the presentation.
-/

namespace UniversalInvolutionGroup.PC

variable {A : Type} {G : GroupLaws A} {g : Ix → A} {m : Nat} {L : G.Linear}
variable {i j k : Ix} {err : Errors} {p : Nat}
local infixr:70 " * " => G.mul

theorem well_all (l : List Nat) : Well 0 l := fun _ _ => Above.start _

private theorem row_xor (a b d e u v : Nat) :
    ((a ^^^ b) ^^^ u) ^^^ (((b ^^^ a) ^^^ (d ^^^ e)) ^^^ v) =
      u ^^^ v ^^^ (e ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases d.testBit i <;>
    cases e.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

namespace Rules

variable (R : Rules G g 0 m L err)
include R

theorem second_eq (ij : i < j)
    (ok : overlap err i.val i.val j.val = some p) : L.φ p = G.one := by
  rw [overlap, if_pos rfl] at ok
  split at ok
  · cases ok
  · rename_i l e sh
    obtain ⟨x,a,b,one,two,rfl⟩ := compare_some ok
    cases two
    have u := R.conjugate (Nat.zero_le _) ij
    have v := R.shifted_conj (Nat.zero_le i.val)
      ((above_corr ij).of_le (show i.val+1 ≤ j.val+1 from Nat.le_succ_of_le ij)) sh
    have t := u.conj (g i)
    rw [G.conj_comp,show g i * g i = G.one from R.sq _ (Nat.zero_le _),
      G.conjugate_fixed ((G.mulOne _).trans (G.oneMul _).symm),
      repr_wing G g ij, G.conj_mul] at t
    have rel := t.trans (u.mul v)
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ← value_cons] at rel
    have final := (R.run_sound (well_all _) one).2
    rw [repr_single] at final
    rw [Nat.xor_zero,Nat.xor_comm]
    exact (rel.trans final).closed

theorem image_square_eq (ij : i < j)
    (ok : overlap err i.val j.val j.val = some p) : L.φ p = G.one := by
  rw [overlap,if_neg (show j.val ≠ i.val from Nat.ne_of_gt ij),if_pos rfl] at ok
  obtain ⟨x,a,b,one,two,rfl⟩ := compare_some ok
  cases two
  have u := (R.conjugate (Nat.zero_le _) ij).square
  rw [G.conj_square_one (R.sq _ (Nat.zero_le _))] at u
  have v := (R.run_sound (well_all _) one).2
  rw [eval_two,repr_zero] at v
  have z := (u.trans v).closed
  simpa only [Nat.zero_xor,Nat.xor_zero] using z

theorem image_row_eq (ij : i < j) (jk : j < k)
    (ok : overlap err i.val j.val k.val = some p) : L.φ p = G.one := by
  rw [overlap,if_neg (show j.val ≠ i.val from Nat.ne_of_gt ij),
    if_neg (show j.val ≠ k.val from Nat.ne_of_lt jk)] at ok
  split at ok
  · cases ok
  · rename_i l e sh
    obtain ⟨x,a,b,one,two,rfl⟩ := compare_some ok
    have ik := Fin.lt_trans ij jk
    have u := R.conjugate (Nat.zero_le _) ik
    have v := R.conjugate (Nat.zero_le _) ij
    have t := R.shifted_conj (Nat.zero_le i.val)
      ((above_corr jk).of_le (show i.val+1 ≤ k.val+1 from Nat.le_succ_of_le ik)) sh
    have c := ((R.row k j (Nat.zero_le _) jk).conj (g i)).trans t
    rw [G.conjugate_comm] at c
    have a₁ := (R.run_sound (well_all _) one).2
    rw [eval_two] at a₁
    have a₂ := (R.run_sound (well_all _) two).2
    rw [value_cons,value_cons,← G.assoc] at a₂
    have b₁ := (u.mul v).trans a₁
    have b₂ := ((v.mul u).mul c).trans a₂
    rw [← G.interchange] at b₂
    have q := b₁.matching b₂
    rwa [row_xor] at q

theorem overlap_eq (ij : i ≤ j) (jk : j ≤ k) (ik : i < k)
    (ok : overlap err i.val j.val k.val = some p) : L.φ p = G.one := by
  rcases Nat.eq_or_lt_of_le (show i.val ≤ j.val from ij) with a|a
  · have e : i = j := Fin.ext a
    subst j
    exact R.second_eq ik ok
  rcases Nat.eq_or_lt_of_le (show j.val ≤ k.val from jk) with b|b
  · have e : j = k := Fin.ext b
    subst j
    exact R.image_square_eq ik ok
  exact R.image_row_eq a b ok

end Rules
end UniversalInvolutionGroup.PC
