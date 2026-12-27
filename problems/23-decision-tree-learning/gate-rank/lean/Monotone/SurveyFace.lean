import Monotone.Cancel

/-! A face is given by its words and signed weights. The two extreme
faces distinguish containment and equality of supports for a conjunction
or disjunction, treating either connective with one forcing value. -/
namespace CubeTree.Survey
open Finset
variable {D : Type} [DecidableEq D]

structure Face (H : Finset D) (b : Bool) where
  words : Finset (D → Bool)
  sign : (D → Bool) → ℤ
  exactWords : ∀ y, y ∈ words ↔ ∀ i, i ∉ H → y i = b
  unit : ∀ y ∈ words, sign y ≠ 0
  reverse : ∀ y ∈ words, ∀ i ∈ H, sign (change i y) = -sign y

variable {H S : Finset D} {b : Bool}

theorem closed (a : Face H b) (y : D → Bool) (hy : y ∈ a.words)
    (i : D) (hi : i ∈ H) : change i y ∈ a.words := by
  apply (a.exactWords _).mpr
  intro j hj
  have ne : j ≠ i := by intro same; exact hj (same.symm ▸ hi)
  simpa [change,ne] using (a.exactWords y).mp hy j hj

def diff (a : Face H b) (g : (D → Bool) → Bool) : ℤ :=
  ∑ y ∈ a.words, if g y then a.sign y else 0

theorem insensitive (a : Face H b) (g : (D → Bool) → Bool) (i : D) (hi : i ∈ H)
    (same : ∀ y ∈ a.words, g (change i y) = g y) : diff a g = 0 := by
  have eq : -diff a g = diff a g := by
    unfold diff
    rw [← sum_neg_distrib]
    refine sum_bij (fun y _ => change i y) (fun y hy => closed a y hy i hi) ?_ ?_ ?_
    · intro x _ y _ h
      exact (twice i x).symm.trans ((congrArg (change i) h).trans (twice i y))
    · intro y hy
      exact ⟨change i y,closed a y hy i hi,twice i y⟩
    · intro y hy
      rw [same y hy,a.reverse y hy i hi]
      cases g y <;> simp
  omega

/-- With forcing value true this is AND, with false this is OR. -/
def pureOn (g : (D → Bool) → Bool) (S : Finset D) (e : Bool) :=
  ∀ y, g y = e ↔ ∀ i ∈ S, y i = e

theorem only_word (a : Face H b) (g : (D → Bool) → Bool)
    (h : H.Nonempty) (e : Bool) (z : D → Bool) (ok : z ∈ a.words)
    (one : ∀ y ∈ a.words, g y = e ↔ y = z) :
    diff a g ≠ 0 := by
  have hit : (∑ y ∈ a.words, if g y = e then a.sign y else 0) = a.sign z := by
    rw [sum_eq_single_of_mem z ok]
    · exact if_pos ((one z ok).mpr rfl)
    · intro y hy ne
      exact if_neg (fun eq => ne ((one y hy).mp eq))
  have nonzero := a.unit z ok
  cases e
  · obtain ⟨i,hi⟩ := h
    have all : (∑ y ∈ a.words, a.sign y) = 0 := by
      simpa [diff] using insensitive a (fun _ => true) i hi (fun _ _ => rfl)
    have add : diff a g + a.sign z = 0 := by
      rw [← hit,diff,← sum_add_distrib]
      refine Eq.trans ?_ all
      apply sum_congr rfl
      intro y _
      cases g y <;> simp
    omega
  · exact fun contra => nonzero (hit.symm.trans contra)

theorem test (a : Face H b) (h : H.Nonempty) (g : (D → Bool) → Bool)
    (e : Bool) (form : pureOn g S e) :
    diff a g ≠ 0 ↔ H ⊆ S ∧ (b = e ∨ S ⊆ H) := by
  constructor
  · intro nz
    constructor
    · intro i hi
      by_contra missed
      apply nz
      apply insensitive a g i hi
      intro y _
      have equiv : g (change i y) = e ↔ g y = e := by
        rw [form, form]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have ne : j ≠ i := by intro eq; subst j; contradiction
        simp [change,ne]
      cases e <;> cases hg : g y <;> cases hc : g (change i y) <;> simp_all
    · by_cases same : b = e
      · exact Or.inl same
      apply Or.inr
      intro j hj
      by_contra outside
      have wrong (y) (hy : y ∈ a.words) : g y ≠ e := by
        intro eq
        exact same (((a.exactWords y).mp hy j outside).symm.trans ((form y).mp eq j hj))
      obtain ⟨i,hi⟩ := h
      apply nz
      apply insensitive a g i hi
      intro y hy
      have p := wrong y hy
      have q := wrong _ (closed a y hy i hi)
      cases e <;> cases hg : g y <;> cases hc : g (change i y) <;> simp_all
  · rintro ⟨sub,fill⟩
    let z := fun i => if i ∈ H then e else b
    have word : z ∈ a.words := (a.exactWords z).mpr (by
      intro i hi
      simp [z,hi])
    apply only_word a g h e z word
    intro y hy
    rw [form]
    constructor
    · intro on
      funext i
      by_cases hi : i ∈ H
      · simpa [z,hi] using on i (sub hi)
      · simpa [z,hi] using (a.exactWords y).mp hy i hi
    · rintro rfl i hi
      rcases fill with eq|back
      · simp [z,eq]
      · simp [z,back hi]

theorem both (lo : Face H false) (hi : Face H true) (h : H.Nonempty)
    (g : (D → Bool) → Bool) (e : Bool) (form : pureOn g S e) :
    (diff lo g ≠ 0 ∧ diff hi g ≠ 0) ↔ H = S := by
  rw [test lo h g e form, test hi h g e form]
  constructor
  · rintro ⟨⟨sub,a⟩,_,b⟩
    apply Subset.antisymm sub
    cases e <;> simp_all
  · rintro rfl
    simp

theorem either (lo : Face H false) (hi : Face H true) (h : H.Nonempty)
    (g : (D → Bool) → Bool) (e : Bool) (form : pureOn g S e) :
    (diff lo g ≠ 0 ∨ diff hi g ≠ 0) ↔ H ⊆ S := by
  rw [test lo h g e form, test hi h g e form]
  cases e <;> simp <;> tauto

end CubeTree.Survey
