import Direct.RepeatCutJoin

/-!
# Repeated search on surviving pairs

The recursive construction uses only the two rows for each index, the
current pins and the numerical search parameters. A face is marked when
there is still a surviving pair. Labeling faces with no pair requires
a separate argument depending on how the list was obtained.
-/

open Finset UniformBarrier Direct.Repetition.Filter
namespace Direct.Repetition.Cut

variable {I R K : Type} [LinearOrder I] [Fintype I] [Field K] [LinearOrder K]
  {G : Rows I R} {S : Finset R} {F : Face I} {t : DT I} {q L k : ℕ}

def rounds (G : Rows I R) (d : ℕ) (δ : K) : ℕ → Finset R → Face I → Batch I
  | 0, _, _ => .stop
  | B+1, S, F =>
    if S.Nonempty then graft G (rounds G d δ B) (search G S F d δ) S F else .stop

variable [IsStrictOrderedRing K]

theorem rounds_shape (G : Rows I R) (S : Finset R) (F : Face I) (d : ℕ) (δ : K) (B : ℕ) :
    OnFace (rounds G d δ B S F) F ∧ (rounds G d δ B S F).depth ≤ B * d := by
  induction B generalizing S F with
  | zero => exact ⟨on_stop F,Nat.zero_le _⟩
  | succ B ih =>
    rw [rounds]
    split
    · obtain ⟨u,free⟩ := search_shape G S F d δ
      obtain ⟨a,b⟩ := graft_shape G S (u := search G S F d δ) ⟨u.1,free⟩
        (rounds G d δ B) (B*d) ih
      rw [Nat.succ_mul,Nat.add_comm (B*d)]
      exact ⟨a,b.trans (Nat.add_le_add_right u.2.1 _)⟩
    · exact ⟨on_stop F,Nat.zero_le _⟩

theorem rounds_score (ctx : RowsOn G S F t q L) (pos : 0 < k)
    (enough : 4*q ≤ 2^k) (B : ℕ) :
    score G (fun _ => (1 : K)) S (rounds G (k+k) (threshold k : K) B S F) ≤
      (S.card : K) / 2^(B*k) := by
  induction B generalizing S F with
  | zero => simp [rounds,score,nsmul_eq_mul]
  | succ B ih =>
    rw [rounds]
    split
    · obtain ⟨u,free⟩ := search_shape G S F (k+k) (threshold k : K)
      have join := graft_score ctx (u := search G S F (k+k) (threshold k : K))
        ⟨u.1,free⟩ (rounds G (k+k) (threshold k : K) B) ((2 : K)^(B*k))
        (fun _ _ r => ih r)
      refine join.trans ?_
      rw [Nat.succ_mul,Nat.add_comm (B*k),pow_add,← div_div]
      exact div_le_div_of_nonneg_right
        (search_contraction ctx.live ctx.correct ctx.stops_le ctx.width pos enough)
        (pow_nonneg zero_le_two _)
    · rename_i empty
      simp [score,not_nonempty_iff_eq_empty.mp empty]

noncomputable def marked (G : Rows I R) (S : Finset R) (F : Face I) (u : Batch I) :=
  (cube F).filter fun x => (run G x S u).Nonempty

theorem marked_le (G : Rows I R) (S : Finset R) (F : Face I) (u : Batch I) :
    ((marked G S F u).card : K) / (cube F).card ≤ mean G S F u := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _x ∈ marked G S F u, (1 : K) := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ marked G S F u, ((run G x S u).card : K) := by
      refine sum_le_sum fun x m => ?_
      exact Nat.one_le_cast.mpr (card_pos.mpr (mem_filter.mp m).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

/-- Depth, expected survivors and the actual fraction of marked words
on the starting face after B optimizations along each unresolved path. -/
theorem repeated (ctx : RowsOn G S F t q L) (pos : 0 < k)
    (enough : 4*q ≤ 2^k) (B : ℕ) :
    let u := rounds G (k+k) (threshold k : K) B S F
    OnFace u F ∧ u.depth ≤ B * (k+k) ∧
      mean G S F u ≤ (S.card : K) / 2^(B*k) ∧
      ((marked G S F u).card : K) / (cube F).card ≤ (S.card : K) / 2^(B*k) := by
  let u := rounds G (k+k) (threshold k : K) B S F
  obtain ⟨ok,dep⟩ := rounds_shape G S F (k+k) (threshold k : K) B
  have avg : mean G S F u ≤ (S.card : K) / 2^(B*k) := by
    rw [mean_eq G S u ok.1 ok.2]
    exact rounds_score ctx pos enough B
  exact ⟨ok,dep,avg,(marked_le G S F u).trans avg⟩

end Direct.Repetition.Cut
