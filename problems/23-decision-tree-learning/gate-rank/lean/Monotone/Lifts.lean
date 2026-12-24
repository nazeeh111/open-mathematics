import Monotone.Extremes

/-! A restricted extreme point can fail to be a global extreme.
We count such failures on a face reached through actual tree probes.
No learning oracle, enumeration of all extrema, or monotonicity is
needed for this counting step. -/
namespace CubeTree.Tree

open Finset
variable {I : Type} {x y p : I → Bool} {t : Tree I}
  {f : (I → Bool) → Bool} {F : Finset I}

def reads (x : I → Bool) (i : I) : Tree I → Prop
| .leaf _ => False
| .ask j a b => i = j ∨ if x j then b.reads x i else a.reads x i

theorem same_answers (t : Tree I) (x y : I → Bool) (i : I)
    (e : t.address x = t.address y) (h : t.reads x i) : x i = y i := by
  induction t with
  | leaf => contradiction
  | ask j a b ha hb =>
    have ax := a.in_range x
    have ay := a.in_range y
    rw [address,address] at e
    rw [reads] at h
    cases hx : x j <;> cases hy : y j <;>
      simp only [hx,hy,ite_true,ite_false,Bool.false_eq_true,Nat.add_right_inj] at e h
    · rcases h with rfl | h
      · exact hx.trans hy.symm
      · exact ha e h
    · omega
    · omega
    · rcases h with rfl | h
      · exact hx.trans hy.symm
      · exact hb e h

theorem unchanged (t : Tree I) (x y : I → Bool)
    (h : ∀ i, t.reads x i → x i = y i) : t.eval x = t.eval y := by
  induction t with
  | leaf => rfl
  | ask j a b ha hb =>
    have eq := h j (by rw [reads]; exact Or.inl rfl)
    cases hx : x j <;> rw [eval,eval,←eq,hx]
    · apply ha
      intro i hi
      exact h i (by rw [reads,hx]; exact Or.inr hi)
    · apply hb
      intro i hi
      exact h i (by rw [reads,hx]; exact Or.inr hi)

def OnFace (F : Finset I) (p x : I → Bool) : Prop := ∀ i ∈ F, x i = p i

def AtFace (f : (I → Bool) → Bool) (F : Finset I) (p x : I → Bool) : Prop :=
  OnFace F p x ∧ ∀ y, OnFace F p y → Below (f x) y x → f y = f x → y = x

def Probed (t : Tree I) (F : Finset I) (p : I → Bool) : Prop :=
  ∀ x, OnFace F p x → ∀ i ∈ F, t.reads x i

theorem required (ok : ∀ z, t.eval z = f z) (reach : t.Probed F p)
    (hx : AtFace f F p x) (i : I) (hi : x i = f x) : t.reads x i := by
  classical
  by_contra hn
  have out : i ∉ F := fun h => hn (reach x hx.1 i h)
  let y : I → Bool := fun j => if i = j then !(f x) else x j
  have hy : OnFace F p y := by
    intro j hj
    have ne : i ≠ j := fun e => out (e ▸ hj)
    simp only [y,ne,ite_false,hx.1 j hj]
  have lo : Below (f x) y x := by
    intro j hj
    by_cases e : i = j
    · exact e ▸ hi
    · simpa only [y,e,ite_false] using hj
  have eq : f y = f x := by
    rw [← ok x, ← ok y]
    symm
    apply t.unchanged
    intro j hj
    have ne : i ≠ j := fun e => hn (e ▸ hj)
    simp only [y,ne,ite_false]
  have bad := congrFun (hx.2 y hy lo eq) i
  simp [y,hi] at bad

theorem signature (ok : ∀ z, t.eval z = f z) (reach : t.Probed F p)
    (hx : AtFace f F p x) :
    ∀ i, (t.reads x i ∧ x i = f x) ↔
      (i ∈ F ∧ p i = f x) ∨ (i ∉ F ∧ x i = f x) := by
  intro i
  by_cases hi : i ∈ F
  · have eq := hx.1 i hi
    have h := reach x hx.1 i hi
    simp [eq,hi,h]
  · simp only [hi,false_and,false_or,not_false_eq_true,true_and]
    exact ⟨And.right, fun e => ⟨required ok reach hx i e,e⟩⟩

theorem merge_face {v : Bool} (hx : OnFace F p x) (hy : OnFace F p y) :
    OnFace F p (mergeAt v x y) := by
  intro i hi
  simp [mergeAt,hx i hi,hy i hi]

theorem inject_face (ok : ∀ z, t.eval z = f z) (hx : AtFace f F p x)
    (hy : AtFace f F p y) (e : t.address x = t.address y) : x = y := by
  obtain ⟨q,r⟩ := t.same_leaf x y (f x) e
  simp only [ok] at q r
  obtain ⟨a,b⟩ := down (f x) x y
  have h := merge_face (v := f x) hx.1 hy.1
  exact (hx.2 _ h a q).symm.trans (hy.2 _ h (by rw [← r]; exact b) (q.trans r))

theorem apart (ok : ∀ z, t.eval z = f z) (reach : t.Probed F p)
    (hx : AtFace f F p x) (hn : ¬ Extreme f x) (hy : Extreme f y) :
    t.address x ≠ t.address y := by
  intro e
  have yh : OnFace F p y := by
    intro i hi
    exact (t.same_answers x y i e (reach x hx.1 i hi)).symm.trans (hx.1 i hi)
  have eq := inject_face ok hx (y:=y) ⟨yh,fun z _ => hy z⟩ e
  exact hn (eq.symm ▸ hy)

/-- A single leaf excess pays for both signs together on every probed face. -/
theorem excess (ok : ∀ z, t.eval z = f z) (reach : t.Probed F p)
    (A B : Finset (I → Bool))
    (base : ∀ y ∈ A, Extreme f y)
    (bad : ∀ x ∈ B, AtFace f F p x ∧ ¬ Extreme f x) :
    A.card + B.card ≤ t.leaves := by
  classical
  have dis : Disjoint A B := disjoint_left.mpr (fun {_} ha hb => (bad _ hb).2 (base _ ha))
  have h : (A ∪ B).card ≤ (range t.leaves).card := by
    refine card_le_card_of_injOn (fun z => t.address z) ?_ ?_
    · intro z _
      exact mem_range.mpr (t.in_range z)
    · intro u hu v hv e
      rcases mem_union.mp hu with a|b <;> rcases mem_union.mp hv with c|d
      · exact t.injection ok (base _ a) (base _ c) e
      · exact (apart ok reach (bad _ d).1 (bad _ d).2 (base _ a) e.symm).elim
      · exact (apart ok reach (bad _ b).1 (bad _ b).2 (base _ c) e).elim
      · exact inject_face ok (bad _ b).1 (bad _ d).1 e
  rwa [card_union_of_disjoint dis, card_range] at h

end CubeTree.Tree
