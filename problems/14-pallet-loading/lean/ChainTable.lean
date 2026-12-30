import ChainEncoding

/-!
# Assembling a table of earlier chains

A table grows only by appending the result of a successful check. This
preserves every previous child index. Processing the positive children in
any order therefore makes them all available to the parent.
-/
namespace PalletLoading.ChainRuns
open Chains

variable {W H X Y l n k : ℕ} {u : Sides} {start table next : List Entry}

/-- A sequence of checked appends, with fixed ambient pallet dimensions. -/
inductive Extension (W H : ℕ) (u : Sides) (start : List Entry) : List Entry → Prop where
  | refl : Extension W H u start start
  | push {table e} (earlier : Extension W H u start table) (v : Node)
      (fit : 0 < v.w ∧ v.w ≤ W ∧ 0 < v.h ∧ v.h ≤ H)
      (ok : evaluate (if v.swap then u.flip else u) table v = some e) :
      Extension W H u start (table ++ [e])

theorem Extension.trans (h : Extension W H u start table) (t : Extension W H u table next) :
    Extension W H u start next := by
  induction t with
  | refl => exact h
  | push _ v fit ok ih => exact .push ih v fit ok

theorem Extension.good (h : Extension W H u start table) (t : Good u.a u.b start) :
    Good u.a u.b table := by
  induction h with
  | refl => exact t
  | push _ v _ ok ih =>
    intro e he
    rcases List.mem_append.mp he with old|last
    · exact ih _ old
    rw [List.mem_singleton.mp last]
    cases swap : v.swap with
    | false =>
      simp only [swap, Bool.false_eq_true, ↓reduceIte] at ok
      exact evaluate_sound ih ok
    | true =>
      simp only [swap, ↓reduceIte] at ok
      exact (evaluate_sound (u := u.flip) ih.flip ok).flip

theorem Extension.lookup {j : ℕ} {e : Entry} (h : Extension W H u start table)
    (ref : start[j]? = some e) : table[j]? = some e := by
  induction h with
  | refl => exact ref
  | push _ _ _ _ ih =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ih
    rwa [List.getElem?_append_left lt]

/-- The appends can be realized by an actual program before any given suffix. -/
theorem Extension.program (h : Extension W H u start table) (suffix : List Node) :
    ∃ p, replay W H u start p = replay W H u table suffix := by
  induction h generalizing suffix with
  | refl => exact ⟨suffix,rfl⟩
  | push _ v fit ok ih =>
    obtain ⟨p,hp⟩ := ih (v :: suffix)
    rw [replay, if_pos fit, ok] at hp
    exact ⟨p,hp⟩

/-- The specified board can be appended as the final node, with full
capacity and at most the prescribed depth, after any valid earlier table. -/
def CanAppend (W H : ℕ) (u : Sides) (X Y n k : ℕ) : Prop :=
  ∀ table, Good u.a u.b table → ∃ before d, d ≤ k ∧
    Extension W H u table (before ++ [⟨X,Y,n,d⟩])

/-- Build all positive children without disturbing the references we chose
for previously built children. Children with zero capacity need no entry. -/
theorem append_children (initial : Good u.a u.b start) (D : Layout X Y l)
    (m t : Fin l → ℕ)
    (strict : ∀ i, 0 < m i → area (D.gap i) < X*Y)
    (child : ∀ i, 0 < m i → CanAppend W H u (D.gap i).w (D.gap i).h (m i) (t i)) :
    ∃ table, ∃ c : References D table, Extension W H u start table ∧
      (∀ i, c.value Entry.count i = m i) ∧ (∀ i, c.value Entry.depth i ≤ t i) := by
  suffices ∀ s : Finset (Fin l), ∃ table, ∃ c : References D table,
      Extension W H u start table ∧
      (∀ j, c.value Entry.count j = if j ∈ s then m j else 0) ∧
      (∀ j, c.value Entry.depth j ≤ t j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let c : References D start := ⟨fun _ => none, fun _ _ eq => by contradiction⟩
    refine ⟨start,c,.refl,?_,fun _ => Nat.zero_le _⟩
    simp [c, References.value]
  | @insert i s _ ih =>
    obtain ⟨old,c,ext,capacity,depth⟩ := ih
    by_cases pos : 0 < m i
    · obtain ⟨before,d,depth_i,add⟩ := child i pos old (ext.good initial)
      let e : Entry := ⟨(D.gap i).w,(D.gap i).h,m i,d⟩
      let newTable := before ++ [e]
      have fresh : newTable[before.length]? = some e := List.getElem?_concat_length
      let update (j : Fin l) := if j = i then some before.length else c.index j
      have valid : ∀ j r, update j = some r → ∃ x, newTable[r]? = some x ∧
          x.w = (D.gap j).w ∧ x.h = (D.gap j).h ∧ area (D.gap j) < X*Y := by
        intro j r hj
        by_cases eq : j = i
        · subst j
          simp only [update, ↓reduceIte, Option.some.injEq] at hj
          subst r
          exact ⟨e,fresh,rfl,rfl,strict i pos⟩
        · simp only [update, eq, ↓reduceIte] at hj
          obtain ⟨x,look,rest⟩ := c.valid j r hj
          exact ⟨x,add.lookup look,rest⟩
      let c' : References D newTable := ⟨update,valid⟩
      have now (field : Entry → ℕ) : c'.value field i = field e := by
        simp [References.value,c',update,fresh]
      have kept (field : Entry → ℕ) (j : Fin l) (ne : j ≠ i) :
          c'.value field j = c.value field j := by
        simp only [References.value,c',update,if_neg ne]
        cases hj : c.index j with
        | none => rfl
        | some r =>
          obtain ⟨x,look,_⟩ := c.valid j r hj
          have still : newTable[r]? = some x := add.lookup look
          simp only [look, still]
      refine ⟨newTable,c',ext.trans add,?_,?_⟩
      · intro j
        by_cases eq : j = i
        · subst j
          rw [now, if_pos (Finset.mem_insert_self _ _)]
        · rw [kept _ _ eq, capacity]
          simp [eq]
      · intro j
        by_cases eq : j = i
        · subst j
          rw [now]
          exact depth_i
        · rw [kept _ _ eq]
          exact depth j
    · refine ⟨old,c,ext,?_,depth⟩
      intro j
      rw [capacity]
      by_cases eq : j = i
      · subst j
        simp [show m i = 0 by omega]
      · simp [eq]

#print axioms Extension.lookup
#print axioms Extension.program
#print axioms append_children

end PalletLoading.ChainRuns
