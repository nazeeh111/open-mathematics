import GuardRules
import SeedReduction

/-!
A rank-three upper bound from commutator identities alone. This first
part is independent of the 2,048-element Cayley certificate.
-/

namespace UniversalInvolutionGroup.ColourDescent.Small

open Atom
local infixl:65 " ⋆ " => Atom.k

abbrev m (i : Comark) := Atom.mark i.castSucc

theorem choices (i j k : Comark) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ l : Comark, l = i ∨ l = j ∨ l = k :=
  (by decide : ∀ a b c : Comark, a ≠ b → a ≠ c → b ≠ c →
    ∀ d : Comark, d = a ∨ d = b ∨ d = c) i j k hij hik hjk

theorem fifth_marks (i j l r s : Comark) : m i ⋆ m j ⋆ m l ⋆ m r ⋆ m s = e := by
  by_cases hij : i = j
  · subst j
    rw [self, zero_l, zero_l, zero_l]
  by_cases hil : i = l
  · subst l
    rw [rep_l, zero_l, zero_l]
  by_cases hjl : j = l
  · subst l
    rw [rep_r, zero_l, zero_l]
  have hc := choices i j l hij hil hjl
  rcases hc r with hr | hr | hr <;> subst r
  · rcases hc s with rfl | rfl | rfl
    · exact top_inner _ _ _
    · exact top_pair _ _ _
    · exact top_outer _ _ _
  · rw [sym (m i) (m j)]
    rcases hc s with rfl | rfl | rfl
    · exact top_pair _ _ _
    · exact top_inner _ _ _
    · exact top_outer _ _ _
  · rw [rep_r, zero_l]

theorem fifth (i j l r s : Comark) :
    F.comm (F.comm (F.comm (F.comm (gen i) (gen j)) (gen l)) (gen r)) (gen s) = one := by
  have h := congrArg Atom.val (fifth_marks i j l r s)
  change includePrefix 3 (F.comm (F.comm (F.comm (F.comm (gen i) (gen j)) (gen l))
    (gen r)) (gen s)) = includePrefix 3 one at h
  simpa only [erase_include] using congrArg (eraseLast 3) h

private theorem mark_test {x : Three} {n : Nat}
    (h : ∀ i, F.UpperTerm n (F.comm x (gen i))) : F.UpperTerm (n+1) x := by
  intro y
  refine induction_on_marks (fun g => F.UpperTerm n (F.comm x g)) ?_ ?_ y
  · change F.UpperTerm n (F.comm x F.one)
    rw [F.comm_one_right]
    exact F.upper_one n
  · intro g i hg
    change F.UpperTerm n (F.comm x (F.mul g (gen i)))
    rw [F.comm_mul_right]
    exact F.upper_mul (h i) (F.upper_conjugate hg _)

theorem class_four (x : Three) : F.UpperTerm 4 x := by
  have gen_four (i : Comark) : F.UpperTerm 4 (gen i) := by
    apply mark_test
    intro j
    apply mark_test
    intro k
    apply mark_test
    intro l
    apply mark_test
    exact fifth i j k l
  exact induction_on_marks (F.UpperTerm 4) (F.upper_one 4)
    (fun _ i hx => F.upper_mul hx (gen_four i)) x

def parModel : Model 3 Nat :=
  (xorModel 0).rename (fun i => 2 ^ i.val) (fun _ => Nat.xor_self _)

def basis : ThreeBasis where
  p := lift parModel
  p_one := rfl
  p_gen := fun _ => rfl
  p_mul := (lift_preserves parModel).2.2.1
  p_inv := (lift_preserves parModel).2.2.2
  bound := class_four

end UniversalInvolutionGroup.ColourDescent.Small
