import Branch

/-!
A chart proposes the possible projected words for each literal gap.
For each numbered row, the accepted positions must be justified directly
by the projected marked tape. The selection function is arbitrary. A wrong
choice of row can only make a verification fail.
-/

namespace FormulaAvoidability.B5.Marked

open Descent

structure Reply where
  prev : Bool
  skip : Nat
  width : Nat
  support : Nat
  answers : Words

def Reply.OK (B : Board β) (m : Letter → List β) (d : Reply) : Prop :=
  d.support = B.responses m d.prev d.width d.answers >>> d.skip

instance (B : Board β) (m : Letter → List β) (d : Reply) :
    Decidable (d.OK B m) := by unfold Reply.OK; infer_instance

structure Chart where
  size : Nat
  row : Fin size → Reply
  index : Nat → Nat → Piece → Fin size

def Chart.OK (C : Chart) (E : Machine β) : Prop :=
  ∀ i, (C.row i).OK E.B E.m

def Chart.lookup (C : Chart) (E : Machine β) (a b : Option Letter) (u : Piece) :
    Option Words :=
  let first := boundarySize E.m a
  let last := boundarySize E.m b
  let d := C.row (C.index first last u)
  if a.isSome == d.prev && first == d.skip && u.span - first - last == d.width &&
      u.mask &&& d.support == u.mask then some d.answers else none

variable {C : Chart} {E : Machine β} {R : Values}

theorem Chart.lookup_sound {a b : Option Letter} {u : Piece} {z : List Letter}
    {xs : Words} (ok : C.OK E) (h : Genuine E.B E.m a b u z) (len : u.span ≤ E.k)
    (cap : Contains E.m E.k E.B) (found : C.lookup E a b u = some xs) : z ∈ xs := by
  apply h.replied cap len
  unfold Chart.lookup at found
  dsimp only at found
  split at found
  · rename_i matchRow
    injection found with eq
    simp only [Bool.and_eq_true, beq_iff_eq] at matchRow
    let i := C.index (boundarySize E.m a) (boundarySize E.m b) u
    have support : (C.row i).support = _ := ok i
    have mask := matchRow.2
    rw [support] at mask
    unfold coversAnswers
    apply beq_iff_eq.mpr
    dsimp only
    rw [←eq, matchRow.1.1.1,matchRow.1.2]
    exact (by rw [←matchRow.1.1.2] at mask; exact mask)
  · contradiction

def decodeRow (C : Chart) (E : Machine β) (R : Values) :
    Option Variable → Row Part → Option (List (Row Letter))
  | i, .last t =>
    (C.lookup E (colorAt R true i) none (run E.B R t)).map (List.map Row.last)
  | i, .step t v r => do
    let here ← C.lookup E (colorAt R true i) (colorAt R false (some v)) (run E.B R t)
    let rest ← decodeRow C E R (some v) r
    return here.flatMap (fun z => rest.map (Row.step z v))

def decodeRows (C : Chart) (E : Machine β) (R : Values) :
    List (Row Part) → Option (List (List (Row Letter)))
  | [] => some [[]]
  | p :: ps => do
    let here ← decodeRow C E R none p
    let rest ← decodeRows C E R ps
    return here.flatMap (fun q => rest.map (List.cons q))

def Clipped (E : Machine β) (R : Values) (clips : Clips) :=
  ∀ s ∈ clips, (run E.B R s).span ≤ E.k

theorem decodeRow_sound {i : Option Variable} {p : Row Part} {q : Row Letter}
    {answers : List (Row Letter)}
    (ok : C.OK E) (cap : Contains E.m E.k E.B)
    (real : Projects (edgeOf E.B E.m R) i p q)
    (size : Clipped E R p.clips) (decoded : decodeRow C E R i p = some answers) :
    q ∈ answers := by
  induction real generalizing answers with
  | @last prev t out good =>
    rw [decodeRow] at decoded
    cases eq : C.lookup E (colorAt R true prev) none (run E.B R t) with
    | none => simp [eq] at decoded
    | some choices =>
      have first := Chart.lookup_sound ok good (size t List.mem_cons_self) cap eq
      rw [eq] at decoded
      change some (choices.map Row.last) = some answers at decoded
      rw [← Option.some.inj decoded]
      exact List.mem_map.mpr ⟨out,first,rfl⟩
  | @step prev t out v row child good _ ih =>
    rw [decodeRow] at decoded
    cases eq : C.lookup E (colorAt R true prev) (colorAt R false (some v))
        (run E.B R t) with
    | none => simp [eq] at decoded
    | some choices =>
      have first := Chart.lookup_sound ok good (size t List.mem_cons_self) cap eq
      cases more : decodeRow C E R (some v) row with
      | none => simp [eq,more] at decoded
      | some rest =>
        have tail := ih (fun _ hx => size _ (List.mem_cons_of_mem _ hx)) more
        simp [eq,more] at decoded
        rw [←decoded]
        exact List.mem_flatMap.mpr ⟨out,first,List.mem_map.mpr ⟨child,tail,rfl⟩⟩

theorem decodeRows_sound {ps : List (Row Part)} {qs : List (Row Letter)}
    {answers : List (List (Row Letter))}
    (ok : C.OK E) (cap : Contains E.m E.k E.B) (real : Images E.B E.m R ps qs)
    (size : Clipped E R (lines ps)) (decoded : decodeRows C E R ps = some answers) :
    qs ∈ answers := by
  induction real generalizing answers with
  | nil => simp [decodeRows] at decoded; simp [←decoded]
  | @cons p q ps qs act _ ih =>
    rw [decodeRows] at decoded
    cases eq : decodeRow C E R none p with
    | none => simp [eq] at decoded
    | some here =>
      have first := decodeRow_sound ok cap act
        (fun _ hx => size _ (List.mem_append_left _ hx)) eq
      cases more : decodeRows C E R ps with
      | none => simp [eq,more] at decoded
      | some rest =>
        have tail := ih (fun _ hx => size _ (List.mem_append_right _ hx)) more
        simp [eq,more] at decoded
        rw [←decoded]
        exact List.mem_flatMap.mpr ⟨q,first,List.mem_map.mpr ⟨qs,tail,rfl⟩⟩

def replyCheck (C : Chart) (E : Machine β) (accept : Values → List (Row Letter) → Bool) :
    GoalCheck := fun _ ps R =>
  match decodeRows C E R ps with
  | none => false
  | some qs => qs.all (accept R)

theorem verified_bound {I : Instance β} {live : Vars} {hint : Nat → List Slot}
    {close : GoalCheck} (ok : verified E I hint close = true)
    (mem : Belongs R (palette E.B (E.options I) live)) :
    Clipped E R (lines (compiled E.B live I.pats)) := by
  obtain ⟨i,hi,rfl⟩ := every_live live
  have branchOK := List.all_eq_true.mp ok i hi
  unfold branch at branchOK
  dsimp only at branchOK
  split at branchOK
  · rename_i emp
    obtain ⟨j,_,e⟩ := List.any_eq_true.mp emp
    have x := mem j
    rw [List.isEmpty_iff.mp e] at x
    contradiction
  · intro s hs
    obtain ⟨fits,_⟩ := Bool.and_eq_true_iff.mp branchOK
    exact Nat.le_trans (mem.fits s _) (of_decide_eq_true (List.all_eq_true.mp fits _ hs))

def Projected (R : Values) (qs : List (Row Letter)) (w : List Letter) : Prop :=
  ∃ σ, (∀ v, σ v ≠ [] ∧ [(R (v,false)).color] <+: σ v ∧ [(R (v,true)).color] <:+ σ v) ∧
    ∀ q ∈ qs, Row.eval σ q <:+: w

theorem checked_step [DecidableEq β] {n : Nat} {I : Instance β}
    {hint : Nat → List Slot} {accept : Values → List (Row Letter) → Bool}
    (correct : Correct E) (chart : C.OK E)
    (ok : verified E I hint (replyCheck C E accept) = true)
    (h : Realized I (apply E.m (iterate n))) :
    ∃ R qs, Projected R qs (iterate n) ∧ accept R qs = true := by
  obtain ⟨live,R,mem,⟨qs,σ,rows,ends,all⟩,success⟩ := verified_sound correct ok h
  have size := verified_bound ok mem
  refine ⟨R,qs,⟨σ,ends,all⟩,?_⟩
  unfold replyCheck at success
  split at success
  · contradiction
  · rename_i decoded
    exact List.all_eq_true.mp success _ (decodeRows_sound chart correct.cap rows size decoded)

#print axioms decodeRows_sound
#print axioms checked_step

end FormulaAvoidability.B5.Marked
