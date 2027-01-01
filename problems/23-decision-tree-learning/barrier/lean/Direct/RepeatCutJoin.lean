import Direct.RepeatCutSearch

/-!
# Joining batches

Every stop gets its own continuation. Both the list of surviving
identities and the face are passed to that continuation. The original
tree and the global stopping bounds are unchanged in the proof.
-/

open Finset Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I R K : Type} [DecidableEq I] {F : Face I} {G : Rows I R}
  {S : Finset R} {t : DT I} {q L : ℕ} {u l h : Batch I} {i : I}

def OnFace (u : Batch I) (F : Face I) : Prop :=
  u.Fresh ∧ ∀ j ∈ u.queries, F j = none

theorem on_stop (F : Face I) : OnFace .stop F := by
  simp [OnFace,Batch.Fresh,Batch.queries]

theorem on_ask : OnFace (.ask i l h) F ↔
    F i = none ∧ OnFace l (pin F i false) ∧ OnFace h (pin F i true) := by
  unfold OnFace
  rw [Batch.Fresh,Batch.queries]
  constructor
  · rintro ⟨⟨nl,nh,fl,fh⟩,free⟩
    refine ⟨free i (mem_insert_self _ _),⟨fl,?_⟩,fh,?_⟩
    · intro j m
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [pin,ne] using free j (mem_insert_of_mem (mem_union_left _ m))
    · intro j m
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [pin,ne] using free j (mem_insert_of_mem (mem_union_right _ m))
  · rintro ⟨free,⟨fl,lo⟩,fh,hi⟩
    refine ⟨⟨?_,?_,fl,fh⟩,?_⟩
    · intro m
      simpa [pin] using lo i m
    · intro m
      simpa [pin] using hi i m
    · intro j m
      by_cases e : j = i
      · exact e.symm ▸ free
      rcases mem_union.mp ((mem_insert.mp m).resolve_left e) with a|a
      · simpa [pin,e] using lo j a
      · simpa [pin,e] using hi j a

def graft (G : Rows I R) (c : Finset R → Face I → Batch I) :
    Batch I → Finset R → Face I → Batch I
  | .stop, S, F => c S F
  | .ask i l h, S, F => .ask i
      (graft G c l (keep G S i false) (pin F i false))
      (graft G c h (keep G S i true) (pin F i true))

theorem graft_shape (G : Rows I R) (S : Finset R) (legal : OnFace u F)
    (c : Finset R → Face I → Batch I) (D : ℕ)
    (next : ∀ T H, OnFace (c T H) H ∧ (c T H).depth ≤ D) :
    OnFace (graft G c u S F) F ∧ (graft G c u S F).depth ≤ u.depth + D := by
  induction u generalizing S F with
  | stop => simpa only [graft,Batch.depth,zero_add] using next S F
  | ask i l h il ih =>
    obtain ⟨free,lo,hi⟩ := on_ask.mp legal
    obtain ⟨fl,dl⟩ := il (keep G S i false) lo
    obtain ⟨fh,dh⟩ := ih (keep G S i true) hi
    rw [graft,Batch.depth,Batch.depth]
    refine ⟨on_ask.mpr ⟨free,fl,fh⟩,?_⟩
    omega

/-- Conditions for one application of the score bound. -/
structure RowsOn (G : Rows I R) (S : Finset R) (F : Face I) (t : DT I) (q L : ℕ) : Prop where
  live : Compatible G S F
  correct : Correct G S t F
  stops_le : ∀ p ∈ S, ways t (G p true) (G p false) ≤ q
  width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L

theorem RowsOn.child (ctx : RowsOn G S F t q L) (free : F i = none) (b : Bool) :
    RowsOn G (keep G S i b) (pin F i b) t q L := by
  have sub : keep G S i b ⊆ S := filter_subset _ _
  exact ⟨compatible_keep ctx.live i b,
    fun p m x fit => ctx.correct p (sub m) x ((fits_pin free).mp fit).1,
    fun p m => ctx.stops_le p (sub m),fun p m => ctx.width p (sub m)⟩

theorem RowsOn.of_read {r : ℕ} (a : Compatible G S F) (ok : Correct G S t F)
    (cap : ∀ j, occurs j t ≤ r) (width : ∀ p ∈ S, ∀ b, (G p b).card ≤ L) :
    RowsOn G S F t (r*L) L :=
  ⟨a,ok,ways_read cap (fun p m => (card_le_card inter_subset_left).trans (width p m true)),width⟩

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem graft_score (ctx : RowsOn G S F t q L) (legal : OnFace u F)
    (c : Finset R → Face I → Batch I) (z : K)
    (next : ∀ T H, RowsOn G T H t q L →
      score G (fun _ => (1 : K)) T (c T H) ≤ (T.card : K) / z) :
    score G (fun _ => (1 : K)) S (graft G c u S F) ≤
      score G (fun _ => (1 : K)) S u / z := by
  induction u generalizing S F with
  | stop => simpa [graft,score,nsmul_eq_mul] using next S F ctx
  | ask i l h il ih =>
    obtain ⟨free,lo,hi⟩ := on_ask.mp legal
    have a := il (ctx.child free false) lo
    have b := ih (ctx.child free true) hi
    rw [graft,score,score]
    refine (div_le_div_of_nonneg_right (add_le_add a b) zero_le_two).trans ?_
    rw [← add_div,div_div,div_div,mul_comm z]

end Direct.Repetition.Cut
