import CutTrees
import CutWitness

/-! The barrier applies to every program accepted by the typed verifier.
The two-run program attains the bound at depth one. These statements
place no complexity restriction on the list supplied to the reader. -/

namespace PalletLoading.Cuts
open ChainRuns Chains

variable {b d J r n : ℕ}

private theorem positive_depth {W H a b c k : ℕ}
    (t : Certified a b W H c k) (hc : 0<c) : 1≤k := by
  cases t with
  | empty => contradiction
  | chain _ _ _ _ _ depth _ =>
    rcases depth.2 with h|⟨i,h⟩ <;> omega

/-- The upper bound covers the original five inputs, in either order
of the sides, after the verifier's own gcd division and rounding. -/
theorem program_bound {A B u v : ℕ} {program : List Node} {limit : Option ℕ}
    (s : Side b) (mod3 : r%3=2) (small : r≤b-2)
    (passes : verify A B u v n program limit=true) :
    let g := u.gcd v
    let W := 3*J*b+1
    let H := 3*b+r
    ((u/g=3 ∧ v/g=b) ∨ (u/g=b ∧ v/g=3)) →
    ((A/g=W ∧ B/g=H) ∨ (A/g=H ∧ B/g=W)) →
    0<n ∧ n≤J*H ∧ (∀ k, limit=some k → 1≤k) := by
  intro g W H tiles walls
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at passes
  obtain ⟨⟨_,_,_,_,yes⟩,accepted⟩ := passes
  obtain ⟨c,k,enough,t,bound⟩ := accept_sound accepted
  have depth := positive_depth t (yes.trans_le enough)
  change Certified (u/g) (v/g) (A/g) (B/g) c k at t
  have tree : Tree 3 b (A/g) (B/g) n := by
    rcases tiles with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at t
    · exact t.tree enough
    · exact t.flip.tree enough
  refine ⟨yes,?_,fun i h => depth.trans (bound i h)⟩
  rcases walls with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at tree
  · exact tree_upper (J:=J) s mod3 small tree
  · exact tree_upper (J:=J) s mod3 small tree.transpose

/-- The best possible answer over all finite programs is already the
answer of one node with two run records and no child references. -/
theorem program_iff (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2) (n : ℕ) (limit : Option ℕ) :
    let W := 3*J*b+1
    let H := 3*b+r
    (∃ program, verify W H 3 b n program limit=true) ↔
      0<n ∧ n≤J*H ∧ (∀ k, limit=some k → 1≤k) := by
  intro W H
  have s : Side b := ⟨by omega,by omega⟩
  constructor
  · rintro ⟨program,pass⟩
    exact program_bound (J:=J) s mod3 small pass
      (Or.inl (by simp [s.gcd])) (Or.inl (by simp [s.gcd,W,H]))
  · intro yes
    exact ⟨_,(pair_accepts side hd hj mod3 small n limit).mpr yes⟩

/-- The same threshold for the geometric tree predicate, including
the empty request. -/
theorem tree_iff (side : b=3*d+1) (hd : 2≤d) (hj : 1≤J)
    (mod3 : r%3=2) (small : r≤b-2) (n : ℕ) :
    Tree 3 b (3*J*b+1) (3*b+r) n ↔ n≤J*(3*b+r) := by
  have s : Side b := ⟨by omega,by omega⟩
  refine ⟨tree_upper s mod3 small,?_⟩
  intro good
  by_cases pos : 0<n
  · have pass := (pair_accepts side hd hj mod3 small n none).mpr
      ⟨pos,good,by simp⟩
    simp only [verify,s.gcd,Nat.div_one,Bool.and_eq_true] at pass
    obtain ⟨_,_,enough,t,_⟩ := accept_sound pass.2
    exact t.tree enough
  · rw [show n=0 by omega]
    exact .empty

/-- At 43 by 26 every verifier program fails at 53 while a depth-one
certificate works at 52 and an unrestricted placement exists at 53. -/
theorem example_reader :
    verify 43 26 3 7 52 (twoMoveProgram 43 26 2) (some 1)=true ∧
    (∀ program limit, verify 43 26 3 7 53 program limit=false) ∧
    RealPacks 43 26 3 7 53 := by
  refine ⟨?_,?_,(example43 53).2.2.mpr le_rfl⟩
  · exact (pair_accepts (d:=2) (b:=7) (J:=2) (r:=5) rfl (by decide) (by decide)
      (by decide) (by decide) 52 (some 1)).mpr (by simp)
  · intro program limit
    cases h : verify 43 26 3 7 53 program limit with
    | false => rfl
    | true =>
      have bad := (program_iff (d:=2) (b:=7) (J:=2) (r:=5) rfl (by decide)
        (by decide) (by decide) (by decide) 53 limit).mp ⟨program,h⟩
      exact absurd bad.2.1 (by decide)

#print axioms program_bound
#print axioms program_iff
#print axioms tree_iff
#print axioms example_reader
end PalletLoading.Cuts
