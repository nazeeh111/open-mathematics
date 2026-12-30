import PowerEarly
import PowerMid
import PowerTrim

/-!
The computation has sixty successive pivots. We store the live word,
the finished pivots and the column sums of the retired suffix. A proof
of equality at each cut is required before continuing from that state.
-/
/-!
A cut of the early-retirement sweep. Before another pass, the parked
suffix participates only through its XOR at each index. The live word
is preserved in full. The first list holds completed pivots backwards.
-/
namespace UniversalInvolutionGroup.PC.Power.Batch.Pivot

abbrev State := Factors × Factors × Factors

def startState (s : Factors) : State := ([], trim s, [])

def nextState (p : State) (i : Index) : State :=
  let step := Early.pass i (Early.send i) p.2.1
  ((i, step.bits)::p.1, step.rest.live, step.rest.parked ++ p.2.2)

def save (p : State) : State :=
  (p.1, p.2.1, normal (sumAt p.2.2) letters)

def advance (p : State) (ps : List Index) : State :=
  save (ps.foldl nextState p)

def finish (p : State) (ps : List Index) : Factors :=
  let z := Early.sweep ps p.2.1 p.2.2
  p.1.reverse ++ z.1 ++ normal (sumAt z.2) (lastIndices.filter keep)

theorem init_eq (s : Factors) :
    shortOrder s = finish (startState s) pivots := by
  rw [Early.correct]
  rfl

theorem sum_normal (a : Index → Nat) (k : Index) (l : List Index) (hl : l.Nodup) :
    sumAt (normal a l) k = if k ∈ l then a k else 0 := by
  induction l with
  | nil => simp [normal, Early.sum_nil]
  | cons i l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    change sumAt ((i,a i)::normal a l) k = _
    rw [sum_single, ih ht]
    by_cases he : k = i
    · subst k; simp [hn]
    · simp [he]

theorem sum_save (p : State) : sumAt (save p).2.2 = sumAt p.2.2 := by
  funext k
  change sumAt (normal _ letters) k = _
  rw [sum_normal _ _ _ nd_letters, if_pos (by simp [letters, fin_mem])]

theorem step (p : State) (i : Index) (ps : List Index) :
    finish p (i::ps) = finish (nextState p i) ps := by
  simp only [finish, nextState, Early.sweep, List.reverse_cons, List.append_assoc,
    List.singleton_append]

theorem agree (p q : State) (ps : List Index)
    (h : p.1 = q.1) (w : p.2.1 = q.2.1) (t : sumAt p.2.2 = sumAt q.2.2) :
    finish p ps = finish q ps := by
  induction ps generalizing p q with
  | nil =>
    have e : sumAt (p.2.1 ++ p.2.2) = sumAt (q.2.1 ++ q.2.2) := by
      funext k
      rw [Early.sum_append, Early.sum_append, w, t]
    simp only [finish, Early.sweep, h, e]
  | cons i ps ih =>
    rw [step, step]
    refine ih _ _ ?_ ?_ ?_
    · simp only [nextState, h, w]
    · simp only [nextState, w]
    · funext k
      simp only [nextState, Early.sum_append, w, t]

theorem advance_eq (p : State) (ps qs : List Index) :
    finish p (ps ++ qs) = finish (advance p ps) qs := by
  induction ps generalizing p with
  | nil =>
    rw [List.nil_append]
    exact agree _ _ _ rfl rfl (sum_save p).symm
  | cons i ps ih =>
    rw [List.cons_append, step, ih]
    rfl

theorem resume {p q : State} {ps : List Index}
    (h : (advance p ps == q) = true) (qs : List Index) :
    finish p (ps ++ qs) = finish q qs := by
  rw [advance_eq, eq_of_beq h]

open Lean

def numbered (i b : Nat) : Factor :=
  (⟨i % 268, Nat.mod_lt _ (by decide)⟩, b)

def triple (h w z : Factors) : State := (h,w,z)

def encodeWord (s : Factors) : MetaM Expr :=
  Meta.mkListLit (mkConst ``Factor) (s.map fun (i,b) =>
    mkApp2 (mkConst ``numbered) (mkRawNatLit i.val) (mkRawNatLit b))

def encodeState (p : State) : MetaM Expr := do
  return mkApp3 (mkConst ``triple) (← encodeWord p.1)
    (← encodeWord p.2.1) (← encodeWord p.2.2)

-- Supply the parked columns in one array pass. This function is
-- only used during elaboration. Every checkpoint is checked against
-- the original tree calculation in "advance" by a kernel reduction.
def propose (p : State) (ps : List Index) : State := Id.run do
  let z := ps.foldl nextState p
  let mut cols := Array.replicate 268 0
  for (i,b) in z.2.2 do
    cols := cols.modify i.val (fun x => b ^^^ x)
  return (z.1, z.2.1, normal (fun i => cols[i.val]!) letters)

-- The metaprogram supplies a list of literal columns. A proof cannot rely
-- on the metaprogram to have computed even one of them correctly.
elab "commState% " n:num : term => do
  let s := commList (binaryCols (Sample.lookup (Sample.generate 2 10 true)))
  encodeState (propose (startState s) (pivots.take n.getNat))

end UniversalInvolutionGroup.PC.Power.Batch.Pivot
