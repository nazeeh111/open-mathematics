import Monotone.RowBudget

/-! A lower price for a hidden call from the shortest explanation on
either side of a module. Also the threshold test for complete nodes. -/
namespace CubeTree.ShortPrice
open Finset Tree
variable {I : Type} [DecidableEq I]

def forces (f : (I → Bool) → Bool) (v : Bool) (P : Finset I) :=
  ∀ (z : I → Bool), (∀ i ∈ P, z i = v) → f z = v

def increasing (f : (I → Bool) → Bool) :=
  ∀ (x y : I → Bool), (∀ i, x i = true → y i = true) → f x = true → f y = true

theorem pins (t : Tree I) (ok : t.fresh) :
    ∃ (P : Finset I) (x : I → Bool) (v : Bool),
      P.card ≤ t.rank ∧ (∀ i, t.omitBit i → i ∉ P) ∧
      ∀ (y : I → Bool), (∀ i ∈ P, y i = x i) → t.eval y = v := by
  induction t with
  | leaf v => exact ⟨∅, fun _ => false,v,by simp,by simp,fun _ _ => rfl⟩
  | ask i a b l r =>
    obtain ⟨ha,hb,fa,fb⟩ := ok
    rcases (fork_bounds a.rank b.rank).2.2 with h|h
    · obtain ⟨P,x,v,small,avoid,ans⟩ := l fa
      refine ⟨insert i P,(fun j => if j = i then false else x j),v,?_,?_,?_⟩
      · rw [rank,card_insert_of_not_mem (avoid i ha)]
        omega
      · intro j hj
        exact fun m => (mem_insert.mp m).elim hj.1 (avoid j hj.2.1)
      intro y agree
      have f : y i = false := by simpa using agree i (mem_insert_self _ _)
      rw [eval,f]
      apply ans
      intro j hj
      have ne : j ≠ i := fun e => avoid i ha (e ▸ hj)
      simpa [ne] using agree j (mem_insert_of_mem hj)
    obtain ⟨P,x,v,small,avoid,ans⟩ := r fb
    refine ⟨insert i P,(fun j => if j = i then true else x j),v,?_,?_,?_⟩
    · rw [rank,card_insert_of_not_mem (avoid i hb)]
      omega
    · intro j hj
      exact fun m => (mem_insert.mp m).elim hj.1 (avoid j hj.2.2)
    intro y agree
    have f : y i = true := by simpa using agree i (mem_insert_self _ _)
    rw [eval,f]
    apply ans
    intro j hj
    have ne : j ≠ i := fun e => avoid i hb (e ▸ hj)
    simpa [ne] using agree j (mem_insert_of_mem hj)

theorem certificate (t : Tree I) (ok : t.fresh)
    (f : (I → Bool) → Bool) (right : ∀ z, t.eval z = f z)
    (mono : increasing f) : ∃ v P, forces f v P ∧ P.card ≤ t.rank := by
  obtain ⟨P,x,v,small,_,answer⟩ := pins t ok
  refine ⟨v,P.filter (fun j => x j = v),?_,(card_filter_le _ _).trans small⟩
  intro z hz
  let y := fun j => if j ∈ P then x j else z j
  have hy : f y = v := (right y).symm.trans (answer y (fun j hj => if_pos hj))
  cases v
  · by_contra! bad
    have on : f z = true := by cases a : f z <;> simp_all
    have up : ∀ i, z i = true → y i = true := by
      intro i hi
      by_cases m : i ∈ P
      · cases b : x i
        · exact False.elim (Bool.noConfusion (hi.symm.trans
            (hz i (mem_filter.mpr ⟨m,b⟩))))
        simp [y,m,b]
      simp [y,m,hi]
    exact Bool.noConfusion (hy.symm.trans (mono z y up on))
  apply mono y z _ hy
  intro i hi
  by_cases m : i ∈ P
  · exact hz i (mem_filter.mpr ⟨m,by simpa [y,m] using hi⟩)
  simpa [y,m] using hi

omit [DecidableEq I] in
/-- All children which meet the threshold on the minimum side can
be taken together. The other side of a complete gate uses a sum. -/
theorem threshold (A : Finset I) (p n : I → ℕ) {t : ℕ} (ht : 0 < t) :
    (∃ S ⊆ A, S.Nonempty ∧ (∀ i ∈ S, t ≤ n i) ∧ t ≤ ∑ i ∈ S, p i) ↔
    t ≤ ∑ i ∈ A.filter (fun j => t ≤ n j), p i := by
  constructor
  · rintro ⟨S,h,_,all,ok⟩
    exact ok.trans (sum_le_sum_of_subset (fun i hi => mem_filter.mpr ⟨h hi,all i hi⟩))
  intro s
  refine ⟨_,filter_subset _ A,?_,fun i hi => (mem_filter.mp hi).2,s⟩
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at s
  omega

end CubeTree.ShortPrice
