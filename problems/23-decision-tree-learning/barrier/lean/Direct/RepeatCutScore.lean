import Direct.RepeatCutFrontier
import Direct.RepeatFilter

/-!
# Counting over all pairs

The comparison batch has the same questions as the truncated tree.
Each surviving leaf contributes exactly one depth-d address to its pair.
Early terminals contribute nothing, even if their incoming path is short.
-/

open Finset UniformBarrier Direct.Repetition.Filter
open scoped Classical
noncomputable section
namespace Direct.Repetition.Cut

variable {I R K : Type} {F : Face I} {t : DT I} {i : I} {b : Bool}
  {G : Rows I R} {S : Finset R}

/-- Forget the labels at batch boundaries. -/
def questions : DT I → Batch I
  | .leaf _ => .stop
  | .ask i l h => .ask i (questions l) (questions h)

theorem questions_depth (t : DT I) : (questions t).depth = depth t := by
  induction t with
  | leaf => rfl
  | ask i l h il ih => rw [questions,Batch.depth,depth,il,ih]

/-- Pair identities are retained even when their requirements coincide. -/
def Compatible (G : Rows I R) (S : Finset R) (F : Face I) :=
  ∀ p ∈ S, Live F (G p true) (G p false)

def Correct (G : Rows I R) (S : Finset R) (t : DT I) (F : Face I) :=
  ∀ p ∈ S, Separates t F (G p true) (G p false)

theorem correct_of_exact {f : Input I → Bool} (exact_on : ∀ x, Fits F x → t.run x = f x)
    (forces : ∀ p ∈ S, ∀ b x, Fits F x → (∀ j ∈ G p b, x j = b) → f x = b) :
    Correct G S t F := by
  intro p hp x fit
  rw [exact_on x fit]
  exact ⟨forces p hp true x fit, forces p hp false x fit⟩

variable [DecidableEq I]

theorem questions_free (fr : Fresh t F) :
    ∀ j ∈ (questions t).queries, F j = none := by
  induction t generalizing F with
  | leaf => simp [questions,Batch.queries]
  | ask i l h il ih =>
    rw [Fresh] at fr
    intro j m
    by_cases e : j = i
    · exact e.symm ▸ fr.1
    rw [questions,Batch.queries] at m
    rcases mem_union.mp ((mem_insert.mp m).resolve_left e) with a|a
    · simpa [pin,e] using il fr.2.1 j a
    · simpa [pin,e] using ih fr.2.2 j a

theorem questions_fresh (fr : Fresh t F) : (questions t).Fresh := by
  induction t generalizing F with
  | leaf => exact True.intro
  | ask i l h il ih =>
    rw [Fresh] at fr
    refine ⟨?_,?_,il fr.2.1,ih fr.2.2⟩
    · intro m
      simpa [pin] using questions_free fr.2.1 i m
    · intro m
      simpa [pin] using questions_free fr.2.2 i m

/-- One comparison batch, independent of the pair. -/
def hidden (t : DT I) (F : Face I) (d : ℕ) := questions (batch t F d)

theorem hidden_shape (t : DT I) (F : Face I) (d : ℕ) :
    (hidden t F d).Fresh ∧ (hidden t F d).depth ≤ d ∧
      ∀ j ∈ (hidden t F d).queries, F j = none := by
  obtain ⟨fr,h⟩ := batch_valid t F d
  exact ⟨questions_fresh fr,(questions_depth _).le.trans h,questions_free fr⟩

theorem live_iff_keep {p : R} (a : Live F (G p true) (G p false)) (i : I) (b : Bool) :
    Live (pin F i b) (G p true) (G p false) ↔ i ∉ G p (!b) := by
  constructor
  · intro v m
    cases b
    · exact v.1 i m (by simp [pin])
    · exact v.2 i m (by simp [pin])
  · intro m
    constructor
    · intro j u
      by_cases e : j = i
      · subst j
        cases b
        · exact (m u).elim
        · simp [pin]
      simpa [pin,e] using a.1 j u
    · intro j u
      by_cases e : j = i
      · subst j
        cases b
        · simp [pin]
        · exact (m u).elim
      simpa [pin,e] using a.2 j u

theorem compatible_keep (a : Compatible G S F) (i : I) (b : Bool) :
    Compatible G (keep G S i b) (pin F i b) := by
  intro p m
  obtain ⟨s,v⟩ := mem_filter.mp m
  exact (live_iff_keep (a p s) i b).mpr v

variable [Field K]

/-- Total mass summed over surviving addresses, before division by the
number of depth-d answer strings. -/
def total (G : Rows I R) (w : R → K) (S : Finset R) (t : DT I) (F : Face I) :=
  ∑ p ∈ S, w p * ((survivors (G p true) (G p false) t F).card : K)

theorem total_keep (w : R → K) (a : Compatible G S F) (fr : Fresh t (pin F i b)) :
    total G w (keep G S i b) t (pin F i b) = total G w S t (pin F i b) := by
  apply sum_subset (filter_subset _ _)
  intro p hp miss
  have dead : ¬ Live (pin F i b) (G p true) (G p false) :=
    fun v => miss (mem_filter.mpr ⟨hp,(live_iff_keep (a p hp) i b).mp v⟩)
  simp [no_survivors fr dead]

theorem total_node (G : Rows I R) (w : R → K) (S : Finset R)
    (i : I) (l h : DT I) (F : Face I) :
    total G w S (.ask i l h) F =
      total G w S l (pin F i false) + total G w S h (pin F i true) := by
  simp only [total,survivors,fork_card,Nat.cast_add,mul_add,sum_add_distrib]

theorem top_score (w : R → K) (a : Compatible G S F) (ok : Correct G S t F)
    (fr : Fresh t F) (d : ℕ) :
    score G w S (questions (top d t)) = total G w S (top d t) F / 2^d := by
  induction d generalizing t F S with
  | zero =>
    rw [top,questions,score,pow_zero,div_one]
    exact sum_congr rfl (fun p hp => by simp [survivors,a p hp])
  | succ d ih =>
    cases t with
    | leaf b =>
      have e : S = ∅ := not_nonempty_iff_eq_empty.mp
        (fun ⟨p,m⟩ => terminal (ok p m) (a p m))
      simp [e,top,questions,score,total]
    | ask i l h =>
      rw [Fresh] at fr
      have lo : Correct G (keep G S i false) l (pin F i false) := by
        intro p m
        exact (separate_children (ok p (mem_filter.mp m).1) fr.1).1
      have hi : Correct G (keep G S i true) h (pin F i true) := by
        intro p m
        exact (separate_children (ok p (mem_filter.mp m).1) fr.1).2
      rw [top,questions,score,ih (compatible_keep a i false) lo fr.2.1,
        ih (compatible_keep a i true) hi fr.2.2,
        total_keep w a (top_fresh d fr.2.1),total_keep w a (top_fresh d fr.2.2),
        ← add_div,div_div,pow_succ,total_node]

theorem hidden_score (w : R → K) (a : Compatible G S F) (ok : Correct G S t F) (d : ℕ) :
    score G w S (hidden t F d) = total G w S (batch t F d) F / 2^d :=
  top_score w a (fun p m => prune_separates (ok p m)) (prune_fresh t F) d

end Direct.Repetition.Cut
