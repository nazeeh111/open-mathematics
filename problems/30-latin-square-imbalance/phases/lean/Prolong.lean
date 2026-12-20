import Balance
import Mathlib.Data.Fintype.Sum

/-! Simultaneous prolongation on an arbitrary collection of disjoint transversals.
The construction includes the empty collection. -/
namespace Balance.Phases

variable {X T : Type*}

def Latin (B : X → X → X) : Prop :=
  (∀ i, Function.Bijective (B i)) ∧ ∀ j, Function.Bijective (fun i => B i j)

structure System (B : X → X → X) (T : Type*) where
  col : T → Equiv.Perm X
  sep : ∀ i, Function.Injective (fun t => col t i)
  hits : ∀ t, Function.Bijective (fun i => B i (col t i))

namespace System
variable {B : X → X → X} (S : System B T)

noncomputable def tag (i j : X) : Option T := by
  classical
  exact if h : ∃ t, S.col t i = j then some h.choose else none

theorem marked (i j : X) (t : T) : S.tag i j = some t ↔ S.col t i = j := by
  classical
  unfold tag
  split
  next h =>
    constructor
    · intro he
      exact (congrArg (fun a => S.col a i) (Option.some.inj he)).symm.trans h.choose_spec
    · intro he
      exact congrArg some (S.sep i (h.choose_spec.trans he.symm))
  next h =>
    constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h ⟨t, he⟩)

noncomputable def extend (D : T → T → T) : X ⊕ T → X ⊕ T → X ⊕ T
  | .inl i, .inl j =>
    match S.tag i j with
    | none => .inl (B i j)
    | some t => .inr t
  | .inl i, .inr t => .inl (B i (S.col t i))
  | .inr t, .inl j => .inl (B ((S.col t).symm j) j)
  | .inr t, .inr u => .inr (D t u)

private theorem old_line (p : X → X) (q : T → X) (g : X → Option T)
    (hp : Function.Injective p) (hg : ∀ x t, g x = some t ↔ q t = x)
    (f : X ⊕ T → X ⊕ T)
    (hf : ∀ x, f (.inl x) = match g x with
      | none => .inl (p x)
      | some t => .inr t)
    (hf' : ∀ t, f (.inr t) = .inl (p (q t))) : Function.Injective f := by
  have cross (x : X) (u : T) : f (.inl x) ≠ f (.inr u) := by
    rw [hf, hf']
    cases hx : g x with
    | none =>
      intro h
      have hq : q u = x := (hp (Sum.inl.inj h)).symm
      have hm := (hg x u).mpr hq
      rw [hx] at hm
      cases hm
    | some t =>
      intro h
      cases h
  intro a b eqn
  cases a with
  | inl x =>
    cases b with
    | inr t => exact False.elim (cross x t eqn)
    | inl y =>
      rw [hf, hf] at eqn
      cases hx : g x <;> cases hy : g y <;> rw [hx, hy] at eqn
      · exact congrArg Sum.inl (hp (Sum.inl.inj eqn))
      · cases eqn
      · cases eqn
      · have he := Sum.inr.inj eqn
        exact congrArg Sum.inl (((hg _ _).mp hx).symm.trans
          ((congrArg q he).trans ((hg _ _).mp hy)))
  | inr t =>
    cases b with
    | inl y => exact False.elim (cross y t eqn.symm)
    | inr u =>
      rw [hf', hf'] at eqn
      have ht := (hg (q u) t).mpr (hp (Sum.inl.inj eqn))
      exact congrArg Sum.inr (Option.some.inj (ht.symm.trans ((hg _ u).mpr rfl)))

private theorem new_line (p : X → X) (q : T → T)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (f : X ⊕ T → X ⊕ T) (hl : ∀ x, f (.inl x) = .inl (p x))
    (hr : ∀ t, f (.inr t) = .inr (q t)) : Function.Injective f := by
  intro a b he
  cases a <;> cases b <;> simp only [hl, hr] at he
  · exact congrArg Sum.inl (hp (Sum.inl.inj he))
  · cases he
  · cases he
  · exact congrArg Sum.inr (hq (Sum.inr.inj he))

theorem latin [Fintype X] [Fintype T] (hb : Latin B)
    {D : T → T → T} (hd : Latin D) : Latin (S.extend D) := by
  constructor
  · intro a
    apply Finite.injective_iff_bijective.mp
    cases a with
    | inl i =>
      exact old_line (B i) (fun t => S.col t i) (S.tag i)
        (hb.1 i).injective (S.marked i)
        _ (fun _ => rfl) (fun _ => rfl)
    | inr t =>
      have hi : Function.Injective (fun j => B ((S.col t).symm j) j) := by
        have h := (S.hits t).injective.comp (S.col t).symm.injective
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using h
      exact new_line _ (D t) hi (hd.1 t).injective _ (fun _ => rfl) (fun _ => rfl)
  · intro a
    apply Finite.injective_iff_bijective.mp
    cases a with
    | inl j =>
      have iff0 (i : X) (t : T) :
          S.tag i j = some t ↔ (S.col t).symm j = i := by
        rw [S.marked, Equiv.symm_apply_eq]
        exact eq_comm
      exact old_line (fun i => B i j) (fun t => (S.col t).symm j)
        (fun i => S.tag i j) (hb.2 j).injective iff0 _ (fun _ => rfl) (fun _ => rfl)
    | inr t =>
      exact new_line _ (fun u => D u t) (S.hits t).injective (hd.2 t).injective
        _ (fun _ => rfl) (fun _ => rfl)

end System
end Balance.Phases
