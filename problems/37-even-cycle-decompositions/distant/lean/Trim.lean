import Std

/- The common vertex list includes suppressed vertices as isolates
in the reduced graph. Each edge contributes both directed arcs. -/
namespace Quartic.Trim
variable {V : Type}
abbrev Shore (V : Type) := V → Bool
abbrev Arcs (V : Type) := List (V × V)

def incl (S T : Shore V) := ∀ v, S v = true → T v = true
def rev (S : Shore V) : Shore V := fun v => !S v
def disjoint (S T : Shore V) := ∀ v, S v = true → T v = false

-- Incidences from v outside S into S.
def indicator [DecidableEq V] (v : V) (S : Shore V) (e : V × V) : Nat :=
  if e.1 = v ∧ S v = false ∧ S e.2 = true then 1 else 0

variable [DecidableEq V]

def degree (v : V) (S : Shore V) (E : Arcs V) : Nat :=
  (E.map (indicator v S)).sum

def sigma (vs : List V) (E : Arcs V) (S : Shore V) :=
  (vs.map fun v => (degree v S E + 1) / 2).sum

def benefit (vs : List V) (E : Arcs V) (S : Shore V) := 6 - sigma vs E S

theorem compare (R P Q : Arcs V) (v : V) (S T : Shore V)
    (extra : ∀ e ∈ P, indicator v S e = 0)
    (kept : ∀ e ∈ R, 0 < indicator v S e → 0 < indicator v T e) :
    degree v S (R++P) ≤ degree v T (R++Q) := by
  have z : degree v S P = 0 := by
    induction P with
    | nil => rfl
    | cons e P ih =>
      have h := ih fun y hy => extra y (.tail _ hy)
      simp only [degree,List.map_cons,List.sum_cons] at h ⊢
      rw [extra e (.head _),h]
  have same : degree v S R ≤ degree v T R := by
    induction R with
    | nil => exact Nat.le_refl _
    | cons e R ih =>
      have h := ih fun y hy => kept y (.tail _ hy)
      have p := kept e (.head _)
      have small : indicator v S e ≤ 1 := by unfold indicator; split <;> decide
      simp only [degree,List.map_cons,List.sum_cons] at h ⊢
      omega
  unfold degree at *
  simp only [List.map_append,List.sum_append]
  omega

theorem degreeScore (S T : Shore V) (vs : List V) (E F : Arcs V)
    (h : ∀ v, degree v S E ≤ degree v T F) :
    sigma vs E S ≤ sigma vs F T := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have p := h v
    simp only [sigma,List.map_cons,List.sum_cons] at ih ⊢
    omega

structure Side (R P : Arcs V) (X W : Shore V) : Prop where
  subset : incl W X
  untouched : ∀ e ∈ P, W e.1 = false ∧ W e.2 = false
  isolated : ∀ e ∈ R, (W e.1 = true → X e.2 = true → W e.2 = true) ∧
                         (W e.2 = true → X e.1 = true → W e.1 = true)

theorem retain (vs : List V) (R P Q : Arcs V) (X W : Shore V)
    (a : Side R P X W) : sigma vs (R++P) W ≤ sigma vs (R++Q) X := by
  apply degreeScore
  intro v
  apply compare
  · intro e he
    simp [indicator,(a.untouched e he).2]
  · intro e he
    unfold indicator
    split
    · next h =>
      have hv : X v = false := by
        cases hx : X v with
        | false => rfl
        | true =>
          have w := (a.isolated e he).2 h.2.2 (by rw [h.1]; exact hx)
          rw [h.1,h.2.1] at w
          contradiction
      rw [ite_eq_left ⟨h.1,hv,a.subset _ h.2.2⟩]
      omega
    · omega

theorem other (vs : List V) (R P Q : Arcs V) (X W : Shore V)
    (a : Side R P X W) : sigma vs (R++P) (rev W) ≤ sigma vs (R++Q) (rev X) := by
  apply degreeScore
  intro v
  apply compare
  · intro e he
    by_cases h : e.1 = v
    · subst v
      simp [indicator,rev,(a.untouched e he).1]
    · simp [indicator,h]
  · intro e he
    unfold indicator
    split
    · next h =>
      have hv : W v = true := by simpa [rev] using h.2.1
      have hw : W e.2 = false := by simpa [rev] using h.2.2
      have hx := a.subset v hv
      have hy : X e.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro yy
        have w := (a.isolated e he).1 (by rw [h.1]; exact hv) yy
        rw [hw] at w
        contradiction
      simp [rev,h.1,hx,hy]
    · omega

def value (vs : List V) (E : Arcs V) (sets : List (Shore V)) :=
  (sets.map (benefit vs E)).sum

theorem packing (vs : List V) (R P Q : Arcs V) (sets : List (Shore V))
    (f : Shore V → Shore V)
    (move : ∀ S ∈ sets, Side R P S (f S) ∨ Side R P (rev S) (rev (f S))) :
    value vs (R++Q) sets ≤ value vs (R++P) (sets.map f) := by
  induction sets with
  | nil => exact Nat.le_refl _
  | cons S sets ih =>
    have h := ih fun z hz => move z (.tail _ hz)
    have light : sigma vs (R++P) (f S) ≤ sigma vs (R++Q) S := by
      rcases move S (.head _) with lo|hi
      · exact retain vs R P Q S (f S) lo
      · have dbl : ∀ T : Shore V, rev (rev T) = T := by intro T; funext v; simp [rev]
        simpa only [dbl] using other vs R P Q _ _ hi
    simp only [value,List.map_cons,List.sum_cons,benefit] at h ⊢
    omega

omit [DecidableEq V]

theorem shrinkBoth {X Y X' Y' : Shore V}
    (x : incl X' X) (y : incl Y' Y) (old : disjoint X Y) :
    disjoint X' Y' := by
  intro v hv
  exact Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp (old v (x v hv)) (y v h))

/-- The complement of the exceptional replacement contains every retained
cyclic component of every other set. -/
theorem keepSeparate {X W : Shore V} (a : incl X W) :
    disjoint X (rev W) ∧ disjoint (rev W) X := by
  constructor
  · intro v hv
    simp [rev,a v hv]
  · intro v hv
    have h : W v = false := by simpa [rev] using hv
    exact Bool.eq_false_iff.mpr (fun x => Bool.eq_false_iff.mp h (a v x))

end Quartic.Trim
