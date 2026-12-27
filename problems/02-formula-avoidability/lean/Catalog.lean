import Compress

/-!
An index into the list of source states and a hint for recovering that
state. Index zero always means the square problem. Other indices encode
two rows with prescribed variable colors. A hint can choose any allowed
index and any expansion, but both the expansion and colors are checked.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

structure Catalog where
  size : Nat
  key : Nat → Nat
  move : Nat → Nat
  trims : Nat → Trim

def Catalog.goal (C : Catalog) (i : Nat) : Instance Letter :=
  if i = 0 then squareGoal else state (C.key i)

def Catalog.survives (C : Catalog) (w : List Letter) : Prop :=
  ∃ i, i < C.size ∧ Realized (C.goal i) w

/-- A word has at most two symbols on either side of a newly absorbed
variable in the proposed data. Larger input numbers just encode different
hints and cannot change the checked identity. -/
def padded (a b : Nat) : List Letter :=
  let v : Letter := ⟨(a-1)%5,Nat.mod_lt _ (by decide)⟩
  let w : Letter := ⟨(b-1)%5,Nat.mod_lt _ (by decide)⟩
  if a = 0 then [] else if b = 0 then [v] else [v,w]

def fromCode (b : Nat) (i : Variable) : List Letter × List Letter :=
  let x := b / (4096 ^ i.val)
  (padded (x%8) (x/8%8),padded (x/64%8) (x/512%8))

def goodMove (C : Catalog) (ps : Body) (g : Colors) (hint : Nat) : Bool :=
  let i := hint % 4096
  let arg := hint / 4096
  i < C.size &&
  if i = 0 then squareAt ps (arg % 2) (arg / 2 % 32) (arg / 64)
  else
    let key := C.key i
    let target := (state key).pats
    if arg = 0 then
      colorKey g == key % 16777216 && signature target == signature ps
    else
      let u := C.trims arg
      colorKey (colorsAfter u g) == key % 16777216 &&
        signature (stretchBody u target) == signature ps

theorem goodMove_sound {C : Catalog} {ps : Body} {g : Colors} {w : List Letter}
    {hint : Nat} (ok : goodMove C ps g hint = true) (h : Colored ps g w) :
    C.survives w := by
  unfold goodMove at ok
  dsimp only at ok
  obtain ⟨hi,test⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨hint % 4096,of_decide_eq_true hi,?_⟩
  unfold Catalog.goal
  split at test
  · rename_i eq
    rw [if_pos eq]
    exact square_of_colored h test
  · rename_i ne
    rw [if_neg ne]
    split at test
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      exact h.yields (eq_of_beq a) (signature_inj (eq_of_beq b)).symm
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      exact (h.contract _ _ (eq_of_beq b)).yields (eq_of_beq a) rfl

def follow (C : Catalog) (R : Values) (qs : List (Row Letter)) : Bool :=
  let ps := qs.map rowBody
  let g := assignments R
  goodMove C ps g (C.move (packed ps g))

theorem follow_sound {C : Catalog} {R : Values} {qs : List (Row Letter)}
    {w : List Letter} (ok : follow C R qs = true) (h : Projected R qs w) :
    C.survives w :=
  goodMove_sound ok h.colored

def shortBase (I : Instance Letter) : Bool :=
  I.pats.any (fun p => 1 < p.length)

private theorem pattern_length {p : Pattern Letter} {σ : Variable → List Letter}
    (hn : ∀ v, Sum.inl v ∈ p → σ v ≠ []) : p.length ≤ (instantiate σ p).length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x p ih =>
    have le := ih (fun _ h => hn _ (List.mem_cons_of_mem _ h))
    cases x with
    | inr a => exact Nat.succ_le_succ le
    | inl v =>
      change p.length + 1 ≤ (σ v ++ instantiate σ p).length
      rw [List.length_append]
      have := List.length_pos_iff.mpr (hn v List.mem_cons_self)
      omega

theorem not_zero {I : Instance Letter} (base : shortBase I = true) :
    ¬ Realized I (iterate 0) := by
  rintro ⟨σ,nz,seen⟩
  obtain ⟨p,hp,large⟩ := List.any_eq_true.mp base
  have big : 1 < p.length := of_decide_eq_true large
  have bound : p.length ≤ 1 :=
    Nat.le_trans (pattern_length (σ:=σ) (p:=p)
      (fun v hv => (nz v ⟨p,hp,hv⟩).1)) (seen _ hp).length_le
  omega

theorem refute_step [DecidableEq β] {E : Machine β} {reply : Chart} {C : Catalog}
    {I : Instance β} {hint : Nat → List Slot} {n : Nat}
    (valid : Correct E) (chart : reply.OK E)
    (passed : verified E I hint (replyCheck reply E (follow C)) = true)
    (ih : ¬ C.survives (iterate n)) : ¬ Realized I (apply E.m (iterate n)) := by
  intro h
  obtain ⟨R,qs,proj,ok⟩ := checked_step valid chart passed h
  exact ih (follow_sound ok proj)

theorem source_closed {E : Machine Letter} {reply : Chart} {C : Catalog}
    (valid : Correct E) (m : E.m = source) (chart : reply.OK E)
    (closed : ∀ i, i < C.size →
      shortBase (C.goal i) = true ∧
      ∃ hint, verified E (C.goal i) hint (replyCheck reply E (follow C)) = true)
    (n : Nat) : ¬ C.survives (iterate n) := by
  induction n with
  | zero =>
    rintro ⟨i,hi,inside⟩
    exact not_zero (closed i hi).1 inside
  | succ n ih =>
    rintro ⟨i,hi,inside⟩
    obtain ⟨hint,passed⟩ := (closed i hi).2
    rw [←iterate_step,←m] at inside
    exact refute_step valid chart passed ih inside

#print axioms goodMove_sound
#print axioms source_closed

end FormulaAvoidability.B5.Marked
