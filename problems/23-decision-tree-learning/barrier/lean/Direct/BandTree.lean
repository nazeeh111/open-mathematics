import Direct.BandPolynomial

/-! A decision tree can be restricted without increasing depth. Its polynomial has degree at most depth over every field. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I K : Type} [Field K]
def height : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max (height l) (height r) + 1

def trim [DecidableEq I] (i : I) (b : Bool) : UniformBarrier.Tree I → UniformBarrier.Tree I
  | .leaf v => .leaf v
  | .ask j l r =>
    if j = i then
      if b then trim i b r else trim i b l
    else .ask j (trim i b l) (trim i b r)

theorem count (T : UniformBarrier.Tree I) : T.leaves ≤ 2^height T := by
  induction T with
  | leaf => simp [UniformBarrier.Tree.leaves,height]
  | ask i l r hl hr =>
    rw [UniformBarrier.Tree.leaves,height,pow_succ,mul_two]
    exact Nat.add_le_add
      (hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

variable [DecidableEq I]

theorem height_trim (T : UniformBarrier.Tree I) (i : I) (b : Bool) :
    height (trim i b T) ≤ height T := by
  induction T with
  | leaf => simp [trim,height]
  | ask j l r hl hr =>
    by_cases hi : j = i
    · cases b <;> simp [trim,hi,height] <;> omega
    simp only [trim,hi,if_false,height]
    omega

def point (S : Finset I) : Input I := fun i => decide (i ∈ S)

def observe (K : Type) [Field K] (T : UniformBarrier.Tree I) : Map I K :=
  fun S => if T.run (point S) then 1 else 0

theorem restrict_tree (K : Type) [Field K] (T : UniformBarrier.Tree I) (i : I) (b : Bool) :
    observe K (trim i b T) = pin (observe K T) i b := by
  have h (x : Finset I) : (trim i b T).run (point x) = T.run (point (setBit i b x)) := by
    induction T with
    | leaf => rfl
    | ask j l r hl hr =>
      by_cases eq : j = i
      · subst j
        cases b <;> simp [trim,UniformBarrier.Tree.run,hl,hr,setBit,point]
      have hj : point (setBit i b x) j = point x j := by
        cases b <;> simp [setBit,point,eq]
      simp only [trim,eq,if_false,UniformBarrier.Tree.run,hj,hl,hr]
  funext x
  simp only [observe,pin,h]

theorem on_branch (K : Type) [Field K] (l r : UniformBarrier.Tree I) (i : I) (b : Bool) :
    pin (observe K (.ask i l r)) i b =
      observe K (trim i b (if b then r else l)) := by
  rw [restrict_tree]
  funext x
  cases b <;> simp [pin,observe,point,setBit,UniformBarrier.Tree.run]

theorem degree_ask {k : ℕ} (f : Map I K) (i : I)
    (hl : Below k (pin f i false)) (hr : Below k (pin f i true)) :
    Below (k+1) f := by
  intro S hs
  by_cases hi : i ∈ S
  · have h : k ≤ (S.erase i).card := by rw [card_erase_of_mem hi]; omega
    have q := link f (not_mem_erase i S)
    rw [insert_erase hi,hr _ h,← pin_out (f := f) (not_mem_erase i S),hl _ h] at q
    simpa using q
  rw [← pin_out hi]
  exact hl S (by omega)

omit [DecidableEq I] in
theorem Below.weaken {f : Map I K} {k t : ℕ} (h : Below k f) (le : k ≤ t) :
    Below t f := fun _ hs => h _ (le.trans hs)

theorem depth_degree (K : Type) [Field K] (T : UniformBarrier.Tree I) :
    Below (height T + 1) (observe K T) := by
  induction T with
  | leaf v =>
    exact constant_below (if v then 1 else 0) (by simp [height])
  | ask i l r hl hr =>
    rw [height]
    apply degree_ask _ i
    · rw [on_branch,restrict_tree,if_neg (by decide : ¬ false = true)]
      exact (hl.condition _ _).weaken (by omega)
    · rw [on_branch,restrict_tree,if_pos rfl]
      exact (hr.condition _ _).weaken (by omega)

theorem eq_labels [Fintype I] {T U : UniformBarrier.Tree I} (e : observe K T = observe K U) :
    ∀ x, T.run x = U.run x := by
  intro x
  let S := univ.filter fun i => x i
  have h : point S = x := by
    funext i
    simp [S,point]
  have v := congrFun e S
  simp only [observe,h] at v
  cases a : T.run x <;> cases b : U.run x <;> simp [a,b] at v ⊢

end Direct.Band
