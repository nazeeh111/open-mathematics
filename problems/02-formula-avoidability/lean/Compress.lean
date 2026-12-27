import Packed

/-!
Two reductions of projected states. A syntactic square gives a genuine
square because every variable is nonempty. A letter adjacent to each
copy of one variable may be absorbed into that variable, with its new
endpoint recorded. Decoding hints are always checked by expanding the
result back to the original pair of fragments.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

def squareGoal : Instance Letter :=
  ⟨[[Sum.inl 0, Sum.inl 0]], fun _ => blankGuard⟩

def squareAt (ps : Body) (row offset size : Nat) : Bool :=
  let p := (ps[row]?.getD []).drop offset
  let r := p.take size
  0 < size && size+size ≤ p.length && decide (r = (p.drop size).take size)

private theorem squareAt_inside {ps : Body} {row i k : Nat} (h : squareAt ps row i k = true) :
    ∃ p ∈ ps, ∃ u : Pattern Letter, u ≠ [] ∧ u ++ u <:+: p := by
  unfold squareAt at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  cases hx : ps[row]? with
  | none =>
    simp [hx] at h
    omega
  | some p =>
    simp only [hx,Option.getD_some] at h
    refine ⟨p,List.mem_of_getElem? hx,(p.drop i).take k,?_,?_⟩
    · apply List.length_pos_iff.mp
      rw [List.length_take]
      omega
    · have step := List.take_append_drop k (p.drop i)
      have more := List.take_append_drop k ((p.drop i).drop k)
      refine List.IsInfix.trans ?_ (List.drop_suffix i p).isInfix
      refine ⟨[],((p.drop i).drop k).drop k,?_⟩
      rw [List.nil_append,List.append_assoc]
      exact (congrArg (fun t => (p.drop i).take k ++ t)
        ((congrArg (· ++ ((p.drop i).drop k).drop k) h.2).trans more)).trans step

private theorem inst_append (σ : Variable → List Letter) (s t : Pattern Letter) :
    instantiate σ (s ++ t) = instantiate σ s ++ instantiate σ t := List.flatMap_append

private theorem inst_infix (σ : Variable → List Letter) {s t : Pattern Letter}
    (h : s <:+: t) : instantiate σ s <:+: instantiate σ t := by
  obtain ⟨l,r,rfl⟩ := h
  rw [inst_append,inst_append]
  exact ⟨_,_,rfl⟩

private theorem inst_nonempty {σ : Variable → List Letter}
    (nz : ∀ v, σ v ≠ []) {u : Pattern Letter} (hu : u ≠ []) :
    instantiate σ u ≠ [] := by
  obtain ⟨x,s,rfl⟩ := List.exists_cons_of_ne_nil hu
  cases x with
  | inl v => simp [instantiate,nz v]
  | inr => simp [instantiate]

theorem square_of_repetition {u w : List Letter} (nz : u ≠ []) (h : u ++ u <:+: w) :
    Realized squareGoal w := by
  refine ⟨fun _ => u,fun v _ => ⟨nz,?_⟩,?_⟩
  · simp [squareGoal, Guard.Holds, blankGuard]
  · intro p mem
    simp [squareGoal] at mem
    subst p
    simpa [instantiate] using h

theorem square_of_colored {ps : Body} {g : Colors} {w : List Letter} {row i k : Nat}
    (h : Colored ps g w) (ok : squareAt ps row i k = true) : Realized squareGoal w := by
  obtain ⟨p,mem,u,nz,inside⟩ := squareAt_inside ok
  obtain ⟨σ,hσ,hp⟩ := h
  have actual := (inst_infix σ inside).trans (hp _ mem)
  rw [inst_append] at actual
  exact square_of_repetition (inst_nonempty (fun v => (hσ v).1) nz) actual

abbrev Trim := Variable → List Letter × List Letter

def stretch (u : Trim) (σ : Variable → List Letter) (v : Variable) : List Letter :=
  (u v).1 ++ σ v ++ (u v).2

def colorsAfter (u : Trim) (g : Colors) (v : Variable) : Letter × Letter :=
  ((u v).1.headD (g v).1, (u v).2.getLast?.getD (g v).2)

def inject (u : Trim) : Symbol → Pattern Letter
  | .inr a => [.inr a]
  | .inl v => (u v).1.map Sum.inr ++ (.inl v :: (u v).2.map Sum.inr)

def stretchBody (u : Trim) (ps : Body) : Body := ps.map (List.flatMap (inject u))

private theorem inst_literal (σ : Variable → List Letter) (w : List Letter) :
    instantiate σ (w.map Sum.inr) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change x :: instantiate σ (w.map Sum.inr) = x :: w
    rw [ih]

private theorem inst_stretched (u : Trim) (σ : Variable → List Letter)
    (p : Pattern Letter) : instantiate (stretch u σ) p = instantiate σ (p.flatMap (inject u)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.flatMap_cons, inst_append, ← ih]
    cases a with
    | inr x => rfl
    | inl v =>
      rw [inject,inst_append,inst_literal]
      change ((u v).1 ++ σ v ++ (u v).2) ++ _ =
        ((u v).1 ++ (σ v ++ instantiate σ ((u v).2.map Sum.inr))) ++ _
      rw [inst_literal, List.append_assoc (u v).1 (σ v)]
      rfl

private theorem head_after {x : Letter} {s : List Letter} (before after : List Letter)
    (hp : [x] <+: s) : [before.headD x] <+: before ++ s ++ after := by
  cases before with
  | nil =>
    change [x] <+: s ++ after
    exact hp.trans (List.prefix_append _ _)
  | cons a l => exact List.prefix_append [a] (l ++ s ++ after)

private theorem last_after {x : Letter} {s : List Letter} (before after : List Letter)
    (hp : [x] <:+ s) : [after.getLast?.getD x] <:+ before ++ s ++ after := by
  by_cases empty : after = []
  · subst after
    rw [List.append_nil]
    exact hp.trans (List.suffix_append _ _)
  obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil (show after.reverse ≠ [] by simpa using empty)
  have eq : after = l.reverse ++ [a] := by simpa using congrArg List.reverse h
  rw [eq,←List.append_assoc]
  simpa using List.suffix_append (before ++ s ++ l.reverse) [a]

theorem Colored.contract {ps : Body} {g : Colors} {w : List Letter} (h : Colored ps g w)
    (qs : Body) (u : Trim) (eq : signature (stretchBody u qs) = signature ps) :
    Colored qs (colorsAfter u g) w := by
  obtain ⟨σ,hσ,hp⟩ := h
  refine ⟨stretch u σ,?_,?_⟩
  · intro v
    obtain ⟨nz,first,last⟩ := hσ v
    exact ⟨by simp [stretch,nz],head_after _ _ first,last_after _ _ last⟩
  · intro q mem
    rw [inst_stretched]
    apply hp
    rw [← signature_inj eq]
    exact List.mem_map.mpr ⟨q,mem,rfl⟩

def state (key : Nat) : Instance Letter :=
  ⟨parseBody 48 (key / 16777216), fun v =>
    let p := endpoint (key % 16777216) v
    pinned p.1 p.2⟩

theorem Colored.yields {ps : Body} {g : Colors} {w : List Letter}
    (h : Colored ps g w) {key : Nat}
    (eq : colorKey g = key % 16777216) (shape : ps = (state key).pats) :
    Realized (state key) w := by
  obtain ⟨σ,hσ,hp⟩ := h
  refine ⟨σ,?_,by rw [← shape];exact hp⟩
  intro v _
  obtain ⟨nz,first,last⟩ := hσ v
  refine ⟨nz,?_,?_,?_⟩
  · simp [state,pinned]
  · intro a b h
    simp [state,pinned,←eq,endpoints_correct] at h
    obtain ⟨rfl,rfl⟩ := h
    constructor
    · obtain ⟨r,e⟩ := first
      rw [←e]
      rfl
    · obtain ⟨r,e⟩ := last
      simp [←e]
  · simp [state,pinned]

#print axioms square_of_colored
#print axioms Colored.contract
#print axioms Colored.yields

end FormulaAvoidability.B5.Marked
