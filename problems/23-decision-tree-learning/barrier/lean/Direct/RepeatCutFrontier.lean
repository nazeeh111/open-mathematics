import Direct.RepeatCutBatch
import Direct.RepeatCutStops

/-!
# Disjoint subtrees at the cut

Each surviving leaf of a batch has depth d. Its remaining subtree
must reach a first common question. Under a free test outside the
intersection the two sets of stopping addresses have distinct first
answers. A pinned test can only decrease the available count.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I : Type} [DecidableEq I] {P N : Finset I} {F : Face I}
  {i : I} {b : Bool} {l h t : DT I} {p : List Bool} {d : ℕ}

/-- Addresses of the leaves on which both rows still survive. -/
def survivors (P N : Finset I) : DT I → Face I → Finset (List Bool)
  | .leaf _, F => if Live F P N then {[]} else ∅
  | .ask i l h, F =>
    fork (survivors P N l (pin F i false)) (survivors P N h (pin F i true))

theorem no_survivors (fr : Fresh t F) (dead : ¬ Live F P N) : survivors P N t F = ∅ := by
  induction t generalizing F with
  | leaf => exact if_neg dead
  | ask i l h il ih =>
    rw [Fresh] at fr
    have low := il fr.2.1 (fun a => dead (live_parent fr.1 a))
    have high := ih fr.2.2 (fun a => dead (live_parent fr.1 a))
    simp [survivors,fork,low,high]

/-- Follow an address in a tree, retaining the subtree and the new face. -/
def below : DT I → Face I → List Bool → Option (DT I × Face I)
  | t, F, [] => some (t,F)
  | .leaf _, _, _ :: _ => none
  | .ask i l _, F, false :: p => below l (pin F i false) p
  | .ask i _ h, F, true :: p => below h (pin F i true) p

theorem at_cut (fr : Fresh t F) (ok : Separates t F P N)
    (m : p ∈ survivors P N (top d t) F) :
    p.length = d ∧ ∃ u G, below t F p = some (u,G) ∧ Live G P N ∧ Separates u G P N := by
  induction d generalizing t F p with
  | zero =>
    by_cases a : Live F P N
    · have e : p = [] := by simpa [top,survivors,a] using m
      subst p
      exact ⟨rfl,t,F,by rw [below],a,ok⟩
    · simp [top,survivors,a] at m
  | succ d ih =>
    cases t with
    | leaf => simp [top,survivors,terminal ok] at m
    | ask i l h =>
      rw [Fresh] at fr
      obtain ⟨lo,hi⟩ := separate_children ok fr.1
      rw [top,survivors,fork] at m
      rcases mem_union.mp m with left|right
      · obtain ⟨q,w,rfl⟩ := mem_image.mp left
        obtain ⟨e,u,G,r,a,k⟩ := ih fr.2.1 lo w
        exact ⟨congrArg Nat.succ e,u,G,r,a,k⟩
      · obtain ⟨q,w,rfl⟩ := mem_image.mp right
        obtain ⟨e,u,G,r,a,k⟩ := ih fr.2.2 hi w
        exact ⟨congrArg Nat.succ e,u,G,r,a,k⟩

theorem frontier_asks (ok : Separates t F P N)
    (m : p ∈ survivors P N (batch t F d) F) :
    p.length = d ∧ ∃ u G x j, below (prune t F) F p = some (u,G) ∧
      Fits G x ∧ Scope P N x ∧ j ∈ P ∩ N ∧ j ∈ u.tested x := by
  obtain ⟨e,u,G,r,a,k⟩ := at_cut (prune_fresh t F) (prune_separates ok) m
  obtain ⟨x,fit,s⟩ := scope_witness a
  obtain ⟨j,c,hit⟩ := must_ask k a fit s
  exact ⟨e,u,G,x,j,r,fit,s,c,hit⟩

theorem free_ways (free : F i = none) (out : i ∉ P ∩ N) :
    localWays (.ask i l h) F P N =
      localWays l (pin F i false) P N + localWays h (pin F i true) P N := by
  unfold localWays
  rw [stops,if_neg out,fork_card]
  simp only [fits_pin free,and_assoc]

theorem pinned_ways (a : Live F P N) (fixed : F i = some b) :
    localWays (if b then h else l) F P N ≤ localWays (.ask i l h) F P N := by
  have out : i ∉ P ∩ N := by
    intro m
    obtain ⟨u,v⟩ := mem_inter.mp m
    simp [live_free a u v] at fixed
  unfold localWays
  rw [stops,if_neg out,fork_card]
  cases b
  · refine le_trans ?_ (Nat.le_add_right _ _)
    exact card_le_card (stops_mono fun _ y => ⟨y,y.2 i false fixed⟩)
  · refine le_trans ?_ (Nat.le_add_left _ _)
    exact card_le_card (stops_mono fun _ y => ⟨y,y.2 i true fixed⟩)

/-- Even the number of stopping nodes reachable inside the face suffices.
The hidden tree may have repeated tests on a path before pruning. -/
theorem count_le (ok : Separates t F P N) (d : ℕ) :
    (survivors P N (batch t F d) F).card ≤ localWays t F P N := by
  induction t generalizing F d with
  | leaf b =>
    rw [no_survivors (batch_valid _ _ _).1 (terminal ok)]
    exact Nat.zero_le _
  | ask i l h il ih =>
    by_cases a : Live F P N
    case neg =>
      rw [no_survivors (batch_valid _ _ _).1 a]
      exact Nat.zero_le _
    cases d with
    | zero =>
      rw [batch,top,survivors,if_pos a,card_singleton]
      exact localWays_pos ok a
    | succ d =>
      cases e : F i with
      | some b =>
        have child : Separates (if b then h else l) F P N := by
          intro x fit
          cases b <;> simpa [UniformBarrier.Tree.run,fit i _ e] using ok x fit
        refine le_trans ?_ (pinned_ways a e)
        cases b
        · simpa [batch,prune,e] using il child (d+1)
        · simpa [batch,prune,e] using ih child (d+1)
      | none =>
        rw [batch,prune,e]
        change (survivors P N (.ask i (batch l (pin F i false) d)
          (batch h (pin F i true) d)) F).card ≤ _
        rw [survivors,fork_card]
        by_cases hit : i ∈ P ∩ N
        · have dead (v : Bool) : ¬ Live (pin F i v) P N :=
            fun y => live_child_not_common y hit
          rw [no_survivors (batch_valid _ _ _).1 (dead false),
              no_survivors (batch_valid _ _ _).1 (dead true)]
          exact Nat.zero_le _
        obtain ⟨lo,hi⟩ := separate_children ok e
        rw [free_ways e hit]
        exact Nat.add_le_add (il lo d) (ih hi d)

theorem frontier_bound (ok : Separates t F P N) (d : ℕ) :
    (survivors P N (batch t F d) F).card ≤ ways t P N :=
  (count_le ok d).trans (localWays_le t F P N)

end Direct.Repetition.Cut
