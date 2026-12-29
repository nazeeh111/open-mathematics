import PhaseWords
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-! Projected phase words have common reductions. Deleting two
overlapping constant runs of the same length gives the same result.
Disjoint deletions commute. -/

namespace PalletLoading.Waste.Phase
open Relation

inductive Drop (p : ℕ) : List ℕ → List ℕ → Prop where
  | block (pre post : List ℕ) (x : ℕ) :
      Drop p (pre ++ (List.replicate p x ++ post)) (pre ++ post)

abbrev Reduces (p : ℕ) := ReflTransGen (Drop p)

variable {p x y : ℕ} {u v w s t : List ℕ}

private theorem compare (u v s t : List ℕ) (e : u++s=v++t) :
    (∃ a, v=u++a ∧ s=a++t) ∨ (∃ a, u=v++a ∧ t=a++s) := by
  induction u generalizing v with
  | nil => exact Or.inl ⟨v,rfl,e⟩
  | cons x u ih =>
    cases v with
    | nil => exact Or.inr ⟨x::u,rfl,e.symm⟩
    | cons y v =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,h⟩ := e
      rcases ih v h with ⟨a,rfl,f⟩|⟨a,rfl,f⟩
      · exact Or.inl ⟨a,rfl,f⟩
      · exact Or.inr ⟨a,rfl,f⟩

private theorem same {m z : List ℕ} (e : List.replicate p x=m++z) :
    z++m=List.replicate p x := by
  have h (a) (f : a∈m++z) : a=x := (List.mem_replicate.mp (e.symm ▸ f)).2
  have n := congrArg List.length e
  rw [List.length_replicate,List.length_append] at n
  apply List.eq_replicate_iff.mpr
  exact ⟨by rw [List.length_append,add_comm,← n],fun a ha => h a
    (List.mem_append.mpr (List.mem_append.mp ha).symm)⟩

private theorem ordered {m : List ℕ} (pre : List ℕ)
    (e : List.replicate p x++s=m++(List.replicate p y++t)) :
    ∃ w, ReflGen (Drop p) (pre++s) w ∧ ReflGen (Drop p) ((pre++m)++t) w := by
  have disjoint (z : List ℕ) (hm : m=List.replicate p x++z)
      (hs : s=z++(List.replicate p y++t)) :
      ∃ w, ReflGen (Drop p) (pre++s) w ∧ ReflGen (Drop p) ((pre++m)++t) w := by
    refine ⟨pre++(z++t),ReflGen.single ?_,ReflGen.single ?_⟩
    · simpa only [List.append_assoc,hs] using Drop.block (p:=p) (pre++z) t y
    · simpa only [List.append_assoc,hm] using Drop.block (p:=p) pre (z++t) x
  rcases compare (List.replicate p x) m s _ e with ⟨z,hm,hs⟩|⟨z,hx,hy⟩
  · exact disjoint z hm hs
  cases z with
  | nil =>
    rw [List.append_nil] at hx
    exact disjoint [] (by simp [hx]) (by simpa using hy.symm)
  | cons a z =>
    have h₁ : a=x := by
      exact (List.mem_replicate.mp (show a∈List.replicate p x by rw [hx]; simp)).2
    have h₂ : a=y := by
      cases p with
      | zero => simp at hx
      | succ p =>
        rw [List.replicate_succ,List.cons_append,List.cons_append] at hy
        exact (List.cons.inj hy).1.symm
    subst y
    have change := same hx
    rw [h₁] at hy change
    rw [← change,List.append_assoc] at hy
    have hs := List.append_cancel_left hy
    rw [List.append_assoc,hs]
    exact ⟨_,ReflGen.refl,ReflGen.refl⟩

private theorem diamond (p : ℕ) (a b c : List ℕ) (x : Drop p a b) (y : Drop p a c) :
    ∃ d, ReflGen (Drop p) b d ∧ ReflTransGen (Drop p) c d := by
  cases x with
  | block u s i =>
    generalize eq : u++(List.replicate p i++s)=w at y
    cases y with
    | block v t j =>
      have both : ∃ d, ReflGen (Drop p) (u++s) d ∧ ReflGen (Drop p) (v++t) d := by
        rcases compare u v _ _ eq with ⟨m,hv,hs⟩|⟨m,hu,ht⟩
        · rw [hv]
          exact ordered u hs
        · rw [hu]
          obtain ⟨d,g,h⟩ := ordered v ht
          exact ⟨d,h,g⟩
      obtain ⟨d,g,h⟩ := both
      exact ⟨d,g,by cases h with
        | refl => exact .refl
        | single h => exact .single h⟩

theorem common (h : PhaseEquivalent p u v) : ∃ w, Reduces p u w ∧ Reduces p v w := by
  have e := equivalence_join_reflTransGen (diamond p)
  change Join (ReflTransGen (Drop p)) u v
  induction h with
  | refl w => exact e.refl w
  | symm _ ih => exact e.symm ih
  | trans _ _ ih jh => exact e.trans ih jh
  | erase pre post x =>
    rw [List.append_assoc]
    exact ⟨pre++post,.single (.block _ _ _),.refl⟩

#print axioms common
end PalletLoading.Waste.Phase
