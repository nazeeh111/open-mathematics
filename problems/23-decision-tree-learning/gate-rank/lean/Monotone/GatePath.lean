import Monotone.MarkSearch

/-! A set of high slots and a minimal pool of low positions. The
support of a successful alternative includes its group's high slots.
All quantifiers below range over actual rows and actual inputs. -/
namespace CubeTree.GatePath
open Tree Finset
variable {I J : Type}

/-- R j u means that u is one of the rows of group j. -/
def enables (R : J → Finset I → Prop) (V : Finset I) : Prop :=
  ∀ j, ∃ u, R j u ∧ u ⊆ V

variable [DecidableEq I]

theorem mandatory (R : J → Finset I → Prop) (V : Finset I)
    (minimal : ∀ i ∈ V, ¬ enables R (V.erase i)) (i : I) (hi : i ∈ V) :
    ∃ j, ∀ u, R j u → u ⊆ V → i ∈ u := by
  by_contra! bad
  apply minimal i hi
  intro j
  obtain ⟨u,hu,sub,miss⟩ := bad j
  refine ⟨u,hu,?_⟩
  intro k hk
  exact mem_erase.mpr ⟨fun eq => miss (eq ▸ hk), sub hk⟩

variable [Fintype I]

def ones (x : I → Bool) := univ.filter fun i => x i = true

/-- The common-enabling property of the full set is lost on removing
any one position. Thus simultaneous success singles out one input. -/
theorem all_ones (R : J → Finset I → Prop)
    (ok : enables R univ) (minimal : ∀ i, ¬ enables R (univ.erase i))
    (x : I → Bool) :
    enables R (ones x) ↔ x = fun _ => true := by
  constructor
  · intro on
    funext i
    obtain ⟨j,hj⟩ := mandatory R univ (fun k _ => minimal k) i (mem_univ i)
    obtain ⟨u,hu,sub⟩ := on j
    exact (mem_filter.mp (sub (hj u hu (subset_univ _)))).2
  rintro rfl
  simpa [ones] using ok

theorem outside (u : Finset I) (x : I → Bool) (i : I) (miss : i ∉ u) :
    u ⊆ ones (toggle i x) ↔ u ⊆ ones x := by
  have eq (k : I) (h : k ∈ u) : k ∈ ones (toggle i x) ↔ k ∈ ones x := by
    have ne : i ≠ k := fun e => miss (e.symm ▸ h)
    simp [ones,toggle,ne]
  exact ⟨fun a k hk => (eq k hk).mp (a hk),fun a k hk => (eq k hk).mpr (a hk)⟩

/-- Every exact tree for this disjunction has one input reading
the full set. Neither the tree nor the input is prescribed. -/
theorem all_queries [Fintype J] (t : Tree I) (R : J → Finset I → Prop)
    (mark : J → I) (ok : enables R univ) (minimal : ∀ i, ¬ enables R (univ.erase i))
    (own : ∀ j k, k ≠ j → ∀ u, R k u → mark j ∉ u)
    (correct : ∀ x, t.eval x = true ↔ ∃ j u, R j u ∧ u ⊆ ones x) :
    ∃ x, PrivateMarks.asked x t = univ := by
  classical
  let hit (j : J) (x : I → Bool) := decide (∃ u, R j u ∧ u ⊆ ones x)
  have eq (j : J) (x : I → Bool) :
      hit j x = true ↔ ∃ u, R j u ∧ u ⊆ ones x := by simp [hit]
  apply PrivateMarks.simultaneous t univ hit mark
  · intro j _ k _ ne x
    have same : hit k (toggle (mark j) x) = true ↔ hit k x = true := by
      rw [eq,eq]
      constructor
      · rintro ⟨u,hu,sub⟩
        exact ⟨u,hu,(outside u x _ (own j k ne u hu)).mp sub⟩
      rintro ⟨u,hu,sub⟩
      exact ⟨u,hu,(outside u x _ (own j k ne u hu)).mpr sub⟩
    cases a : hit k (toggle (mark j) x) <;> cases b : hit k x <;> first | rfl | simp [a,b] at same
  · intro x
    rw [← all_ones R ok minimal x]
    simp only [eq,mem_univ,forall_const,enables]
  intro x
  rw [correct]
  simp only [eq,mem_univ,true_and]

theorem rounds (r old new : ℕ) (less : new ≤ old) :
    r - old ≤ r - new := by omega

theorem passages (D k m : ℕ) (first : m+1 ≤ D) (drops : 2*k+1 ≤ m) :
    k+1 ≤ D/2 := by omega

end CubeTree.GatePath
