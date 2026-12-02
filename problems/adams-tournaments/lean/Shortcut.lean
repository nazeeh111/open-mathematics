import Std
namespace Adam.Shortcut

variable {V : Type} [DecidableEq V]
abbrev Arc (V : Type) := V → V → Bool

def chain (A : Arc V) : List V → Bool
  | i :: j :: rest => A i j && chain A (j :: rest)
  | _ => true

-- The same ordered interior represents a lost or gained cycle.
def path (A : Arc V) (u v : V) (xs : List V) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    let last := (x :: rest).getLast (by simp)
    decide ((x :: rest).Nodup ∧ u ∉ x :: rest ∧ v ∉ x :: rest) &&
      chain A (x :: rest) && A u x && A last v

theorem injectInterior {A : Arc V} {u v : V}
    (total : ∀ i j, i ≠ j → A i j = false → A j i = true)
    (noShort : ∀ x, A u x = true → A x v = true → False)
    (xs : List V) (h : path A u v xs = true) : path A v u xs = true := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    simp only [path, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨simple, hu, hv⟩, links⟩, first⟩, last⟩ := h
    refine ⟨⟨⟨⟨simple, hv, hu⟩, links⟩, ?_⟩, ?_⟩
    · apply total x v
      · intro eq
        exact hv (eq ▸ List.mem_cons_self)
      · cases e : A x v <;> simp_all [noShort x first]
    · apply total u _
      · intro eq
        exact hu (eq ▸ List.getLast_mem _)
      · cases e : A u ((x :: rest).getLast (by simp))
        · rfl
        · exact (noShort _ e last).elim

private theorem compare {α : Type} (p q : α → Bool)
    (sub : ∀ x, p x = true → q x = true) (s : List α) :
    (s.filter p).length ≤ (s.filter q).length ∧
    ((∃ x ∈ s, p x = false ∧ q x = true) →
      (s.filter p).length < (s.filter q).length) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp_all [List.filter_cons, List.mem_cons] <;> grind

theorem strictLoss {A : Arc V} {u v w : V}
    (total : ∀ i j, i ≠ j → A i j = false → A j i = true)
    (noShort : ∀ x, A u x = true → A x v = true → False)
    (v_ne : v ≠ w) (u_ne : u ≠ w)
    (vw : A v w = true) (wu : A w u = true)
    (interiors : List (List V)) (witness : [w] ∈ interiors) :
    (interiors.filter (path A u v)).length <
    (interiors.filter (path A v u)).length := by
  apply (compare _ _ (injectInterior total noShort) interiors).2
  refine ⟨[w], witness, ?_, ?_⟩
  · cases e : A u w <;> cases f : A w v <;> simp_all [path, chain]
  · simp [path, chain, v_ne, u_ne, vw, wu]

#print axioms injectInterior
#print axioms strictLoss
end Adam.Shortcut
