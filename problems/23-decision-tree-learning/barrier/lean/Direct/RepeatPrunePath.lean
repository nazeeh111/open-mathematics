import Direct.RepeatPruneRare

/-!
# Locating a retained test in the original tree

The address of a vertex is the list of answers leading to it. A question
in the output comes from a specific unmarked original address, with the
output address obtained by deleting the skipped answers. Its retained
face is contained in its original assignment and both influences pass.
-/

open UniformBarrier
noncomputable section
namespace Direct.Repetition.Prune
open Cut

variable {I : Type} [DecidableEq I] {A F G B : Face I} {i j : I} {t o : DT I}
    {p q : List Bool} {d : ℕ}

/-- At address p in a tree started on F, the node asks i on face G. -/
inductive Vertex : Face I → DT I → List Bool → Face I → I → Prop where
  | root {F i l r} : Vertex F (.ask i l r) [] F i
  | left {F i l r p G j} (v : Vertex (pin F i false) l p G j) :
      Vertex F (.ask i l r) (false :: p) G j
  | right {F i l r p G j} (v : Vertex (pin F i true) r p G j) :
      Vertex F (.ask i l r) (true :: p) G j

omit [DecidableEq I] in
theorem Under.trans (a : Under F A) (b : Under A B) : Under F B :=
  fun i v e => b i v (a i v e)

theorem Vertex.extends_face (v : Vertex F t q G j) (fr : Fresh t F) :
    Under F G ∧ G j = none := by
  induction v with
  | root => exact ⟨.refl _,fr.1⟩
  | left _ ih =>
    rw [Fresh] at fr
    obtain ⟨u,free⟩ := ih fr.2.1
    exact ⟨((Under.refl _).drop fr.1 false).trans u,free⟩
  | right _ ih =>
    rw [Fresh] at fr
    obtain ⟨u,free⟩ := ih fr.2.2
    exact ⟨((Under.refl _).drop fr.1 true).trans u,free⟩

theorem Vertex.unique (v : Vertex F t p G i) (w : Vertex F t q G j) (fr : Fresh t F) :
    p = q ∧ i = j := by
  have cannot (z : Face I) (k : I) (free : z k = none) (b : Bool) :
      ¬ Under (pin z k b) z := by
    intro u
    have clash := u k b (by simp [pin])
    simp [free] at clash
  have mismatch (z : Face I) (k : I) (W : Face I)
      (lo : Under (pin z k false) W) (hi : Under (pin z k true) W) : False := by
    have low := lo k false (by simp [pin])
    have high := hi k true (by simp [pin])
    simp [low] at high
  induction v generalizing q j with
  | root =>
    rw [Fresh] at fr
    cases w with
    | root => exact ⟨rfl,rfl⟩
    | left w => exact (cannot _ _ fr.1 false (w.extends_face fr.2.1).1).elim
    | right w => exact (cannot _ _ fr.1 true (w.extends_face fr.2.2).1).elim
  | left v ih =>
    rw [Fresh] at fr
    cases w with
    | root => exact (cannot _ _ fr.1 false (v.extends_face fr.2.1).1).elim
    | left w =>
      obtain ⟨eq,e⟩ := ih w fr.2.1
      exact ⟨congrArg (List.cons false) eq,e⟩
    | right w => exact (mismatch _ _ _ (v.extends_face fr.2.1).1 (w.extends_face fr.2.2).1).elim
  | right v ih =>
    rw [Fresh] at fr
    cases w with
    | root => exact (cannot _ _ fr.1 true (v.extends_face fr.2.2).1).elim
    | left w => exact (mismatch _ _ _ (w.extends_face fr.2.1).1 (v.extends_face fr.2.2).1).elim
    | right w =>
      obtain ⟨eq,e⟩ := ih w fr.2.2
      exact ⟨congrArg (List.cons true) eq,e⟩

variable [Fintype I] {f : Input I → Bool} {M : Marking I} {τ : ℚ}

theorem Vertex.width_eq (v : Vertex F t q G j) (fr : Fresh t F) :
    width G = width F + q.length := by
  induction v with
  | root => simp
  | left _ ih =>
    rw [Fresh] at fr
    rw [ih fr.2.1,width_pin fr.1,List.length_cons]
    omega
  | right _ ih =>
    rw [Fresh] at fr
    rw [ih fr.2.2,width_pin fr.1,List.length_cons]
    omega

/-- This tracks the mark of the individual original occurrence, even if
the same label occurs in many places. -/
theorem Trim.origin (h : Trim f τ M A F d t o) (v : Vertex F o q G j) :
    ∃ p B, Vertex A t p B j ∧ q.Sublist p ∧ p.length < d ∧
      Under G B ∧ B j = none ∧ ¬ M p B j ∧ τ ≤ influence f B j ∧ τ ≤ influence f G j := by
  induction h generalizing q G j with
  | leaf | stop => cases v
  | keep u a pass _ _ il ir =>
    cases v with
    | root => exact ⟨[],_,.root,.slnil,Nat.succ_pos _,u,a,pass⟩
    | left v =>
      obtain ⟨p,B,w,sub,dep,good⟩ := il v
      exact ⟨false :: p,B,.left w,.cons₂ _ sub,Nat.succ_lt_succ dep,good⟩
    | right v =>
      obtain ⟨p,B,w,sub,dep,good⟩ := ir v
      exact ⟨true :: p,B,.right w,.cons₂ _ sub,Nat.succ_lt_succ dep,good⟩
  | left _ _ il =>
    obtain ⟨p,B,w,sub,dep,good⟩ := il v
    exact ⟨false :: p,B,.left w,.cons _ sub,Nat.succ_lt_succ dep,good⟩
  | right _ _ ir =>
    obtain ⟨p,B,w,sub,dep,good⟩ := ir v
    exact ⟨true :: p,B,.right w,.cons _ sub,Nat.succ_lt_succ dep,good⟩

/-- Explicit address form of the skipping lemma. -/
theorem skipping_vertices (t : DT I) (M : Marking I) (D : ℕ) (τ : ℚ)
    (fr : Fresh t blank) (rate : 0 ≤ τ) :
    ∃ o, Fresh o blank ∧ depth o ≤ D ∧ o.leaves ≤ t.leaves ∧
      (∀ q G j, Vertex blank o q G j →
        ∃ p B, Vertex blank t p B j ∧ q.Sublist p ∧ p.length < D ∧
          Under G B ∧ B j = none ∧ ¬ M p B j ∧ τ ≤ influence t.run B j ∧
          τ ≤ influence t.run G j) ∧
      dist t.run o.run ≤ (t.leaves : ℚ) / 2^D + markedSum t.run M blank t D / 2 +
        D * τ / 2 := by
  obtain ⟨o,h,fo,dep,leaves,_,_,err⟩ := skipping_tests t M D τ fr rate
  exact ⟨o,fo,dep,leaves,fun _ _ _ v => h.origin v,err⟩

end Direct.Repetition.Prune
