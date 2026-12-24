import Monotone.Rank

/-! Relabel a marked collection of leaves, then bound rank by the number
of marked leaves. A tree constant on every input can have high syntactic
rank, so the proof produces an equivalent pruned tree. -/
namespace CubeTree.Tree
variable {I : Type}

def positives : Tree I → ℕ
| .leaf z => if z then 1 else 0
| .ask _ a b => a.positives + b.positives

theorem all_zero (t : Tree I) (h : t.positives = 0) (x : I → Bool) :
    t.eval x = false := by
  induction t with
  | leaf z => cases z <;> simp_all [positives,eval]
  | ask i a b ha hb =>
    rw [positives] at h
    rw [eval,ha (by omega),hb (by omega)]
    simp

lemma join_sparse {l r x y : ℕ}
    (a : 2^l ≤ max 1 (2*x)) (b : 2^r ≤ max 1 (2*y))
    (nonempty : 0 < x+y) :
    2 ^ fork l r ≤ max 1 (2*(x+y)) := by
  by_cases e : l = r
  · subst r
    unfold fork
    rw [if_pos rfl,pow_succ]
    omega
  · unfold fork
    rw [if_neg e]
    rcases le_total l r with h|h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega

theorem sparse_rank (t : Tree I) :
    ∃ u : Tree I, (∀ x, u.eval x = t.eval x) ∧ 2^u.rank ≤ max 1 (2*t.positives) := by
  induction t with
  | leaf z =>
    exact ⟨.leaf z,fun _ => rfl,by rw [rank,pow_zero]; exact le_max_left _ _⟩
  | ask i a b ha hb =>
    by_cases h : (ask i a b).positives = 0
    · exact ⟨.leaf false,fun x => (all_zero _ h x).symm,by simp [rank,h]⟩
    obtain ⟨u,hu,lu⟩ := ha
    obtain ⟨v,hv,lv⟩ := hb
    refine ⟨.ask i u v,fun x => ?_,?_⟩
    · simp only [eval,hu,hv]
    · rw [positives] at h
      rw [rank,positives]
      exact join_sparse lu lv (by omega)

theorem sparse_bound (t : Tree I) (k : ℕ) (small : 2*t.positives ≤ 2^k) :
    ∃ u : Tree I, (∀ x, u.eval x = t.eval x) ∧ u.rank ≤ k := by
  obtain ⟨u,hu,lu⟩ := sparse_rank t
  refine ⟨u,hu,?_⟩
  by_contra! h
  have e : (2 : ℕ)^k < 2^u.rank := Nat.pow_lt_pow_right (by decide) h
  have a : 1 ≤ (2 : ℕ)^k := Nat.one_le_pow k 2 (by decide)
  omega

end CubeTree.Tree
