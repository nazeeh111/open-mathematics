import MachineCoding

/-! Run a deterministic machine on output symbols of a control
block that returns to position zero. Each cell is decoded when
first visited. After it is rewritten it holds the simulated symbol
directly. No bound on the number of visits is required. -/
namespace ThreeRows.Bounded.Tableau.TapeMachine
open Bits Block

abbrev zeroBits := fun _ : Nat => false

/-- The current instruction leaves the head, symbol and state
unchanged. This is a locally recognizable halting convention. -/
def Quiet (m : Machine) (x : Config m) :=
  m.step x.state (x.tape x.pos) false = ⟨x.state,x.tape x.pos,.stay⟩

def Fixed (m : Machine) := ∀ s a b, m.step s a b = m.step s a false

theorem Quiet.stable {m : Machine} {x : Config m} (h : Quiet m x) :
    m.advance x false = x := by
  unfold Quiet at h
  simp only [Machine.advance,h,move]
  have e : (fun j => if j = x.pos then x.tape x.pos else x.tape j) = x.tape := by
    funext i
    split <;> simp_all
  rw [e]

theorem Quiet.later {m : Machine} {w : Word} {t : Nat}
    (h : Quiet m (m.run w zeroBits t)) (u : Nat) (le : t ≤ u) :
    m.run w zeroBits u = m.run w zeroBits t := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [Machine.run,ih]
    exact h.stable

theorem Fixed.run {m : Machine} (h : Fixed m) (w : Word) (b : Nat → Bool) (t : Nat) :
    m.run w b t = m.run w zeroBits t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Machine.run,Machine.run,ih]
    unfold Fixed at h
    simp only [Machine.advance,h,zeroBits]

structure Chain (A : Type) where
  block : Block A
  input : Option Bool → A
  out : A → Option Bool
  next : Machine
  labels : Numbering (Sum block.Q (Fin next.states))
  alphabet : Numbering (Sum A (Fin next.alphabet))

namespace Chain
variable {A : Type} (z : Chain A)

abbrev Tag (z : Chain A) := Sum z.block.Q (Fin z.next.states)
abbrev Letter (z : Chain A) := Sum A (Fin z.next.alphabet)

def pre (a : z.Letter) : A :=
  match a with
  | .inl u => u
  | .inr _ => z.input none

def post (a : z.Letter) : Fin z.next.alphabet :=
  match a with
  | .inl u => z.next.initial (z.out u)
  | .inr v => v

def loc (q : Option z.block.Q) : z.Tag :=
  match q with
  | some k => .inl k
  | none => .inr z.next.start

def act (s : z.Tag) (a : z.Letter) : Instruction z.labels.count z.alphabet.count :=
  match s with
  | .inl k =>
    let v := z.block.step k (z.pre a) false
    ⟨z.labels.code (z.loc v.next),z.alphabet.code (.inl v.write),v.way⟩
  | .inr k =>
    let v := z.next.step k (z.post a) false
    ⟨z.labels.code (.inr v.target),z.alphabet.code (.inr v.write),v.way⟩

def machine : Machine where
  states := z.labels.count
  alphabet := z.alphabet.count
  start := z.labels.code (.inl z.block.start)
  initial a := z.alphabet.code (.inl (z.input a))
  step s a _ := z.act (z.labels.read s) (z.alphabet.read a)
  final s := match z.labels.read s with
    | .inl _ => false
    | .inr v => z.next.final v

def pack (s : z.Tag) (i : Nat) (f : Nat → z.Letter) : Config z.machine :=
  ⟨i,z.labels.code s,fun j => z.alphabet.code (f j)⟩

theorem advance (s : z.Tag) (i : Nat) (f : Nat → z.Letter) :
    let m := z.act s (f i)
    z.machine.advance (z.pack s i f) false =
      ⟨move m.way i,m.target,fun j => if j = i then m.write else z.alphabet.code (f j)⟩ := by
  simp only [Machine.advance,machine,pack,Numbering.correct]

def before (s : Option z.block.Q) (h : Head A) : Config z.machine :=
  z.pack (z.loc s) h.pos (fun j => .inl (h.cells j))

theorem encode_step {k : z.block.Q} {x y : Head A} {r : Option z.block.Q}
    (h : z.block.tick k x false = (r,y)) :
    z.machine.advance (z.before (some k) x) false = z.before r y := by
  simp only [tick,Prod.mk.injEq] at h
  rw [before,before,z.advance,← h.1,← h.2]
  simp only [loc,act,pre,pack,Head.change,Head.see,Config.mk.injEq,true_and]
  funext i
  split <;> rfl

theorem before_run {s e : Option z.block.Q} {x y : Head A} {t u : Nat} {w : Word}
    (h : Path z.block zeroBits t s x u e y)
    (a : z.machine.run w zeroBits t = z.before s x) :
    z.machine.run w zeroBits u = z.before e y := by
  induction h with
  | stop => exact a
  | go step _ ih =>
    apply ih
    rw [Machine.run,a]
    exact z.encode_step step

def matching (u : Config z.machine) (v : Config z.next) :=
  ∃ f : Nat → z.Letter, u = z.pack (.inr v.state) v.pos f ∧
    ∀ j, z.post (f j) = v.tape j

theorem matched_step {u : Config z.machine} {v : Config z.next} (h : z.matching u v) :
    z.matching (z.machine.advance u false) (z.next.advance v false) := by
  obtain ⟨f,rfl,ok⟩ := h
  let a := z.next.step v.state (v.tape v.pos) false
  refine ⟨fun j => if j = v.pos then .inr a.write else f j,?_,?_⟩
  · rw [z.advance]
    simp only [act,ok,Machine.advance,pack,Config.mk.injEq,true_and]
    funext j
    split <;> rfl
  · intro j
    simp only [Machine.advance]
    split <;> simp [post,a,← ok]

theorem matched_after {t : Nat} {w v : Word}
    (h : z.matching (z.machine.run w zeroBits t) (z.next.beginOn v)) (d : Nat) :
    z.matching (z.machine.run w zeroBits (t+d)) (z.next.run v zeroBits d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ,Machine.run,Machine.run]
    exact z.matched_step ih

theorem preserve_halt {u : Config z.machine} {v : Config z.next} (h : z.matching u v)
    (stop : Quiet z.next v) : Quiet z.machine (z.machine.advance u false) := by
  obtain ⟨f,rfl,ok⟩ := h
  unfold Quiet at *
  rw [z.advance]
  simp only [act,ok,stop,move,if_pos rfl,if_true,machine,Numbering.correct]
  simp only [post,stop]

theorem reading {v w : Word} {t : Nat} {f : Nat → A}
    (r : Executes z.block zeroBits 0 ⟨0,fun i => z.input w[i]?⟩ t ⟨0,f⟩)
    (ok : ∀ j, z.out (f j) = v[j]?) (d : Nat) :
    z.machine.final (z.machine.run w zeroBits (t+d)).state =
      z.next.final (z.next.run v zeroBits d).state ∧
      (Quiet z.next (z.next.run v zeroBits d) →
        Quiet z.machine (z.machine.run w zeroBits (t+d+1))) := by
  have h := z.before_run (w := w) r rfl
  rw [Nat.zero_add] at h
  have e : z.matching (z.machine.run w zeroBits t) (z.next.beginOn v) :=
    ⟨fun j => .inl (f j),h,fun j => congrArg z.next.initial (ok j)⟩
  constructor
  · obtain ⟨_,eq,_⟩ := z.matched_after e d
    rw [eq]
    simp only [machine,pack,Numbering.correct]
  · rw [Machine.run]
    exact z.preserve_halt (z.matched_after e d)

end Chain

theorem finite_indices (n : Nat) : FiniteList (Fin n) :=
  ⟨List.finRange n,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem compose {A : Type} (finite : FiniteList A) (p : Block A)
    (input : Option Bool → A) (out : A → Option Bool) (m : Machine) :
    ∃ r : Machine, Fixed r ∧
      ∀ w v t f,
        Executes p zeroBits 0 ⟨0,fun i => input w[i]?⟩ t ⟨0,f⟩ →
        (∀ j, out (f j) = v[j]?) → ∀ d,
        r.final (r.run w zeroBits (t+d)).state = m.final (m.run v zeroBits d).state ∧
          (Quiet m (m.run v zeroBits d) → Quiet r (r.run w zeroBits (t+d+1))) := by
  obtain ⟨s⟩ := number (p.finite.either (finite_indices m.states))
  obtain ⟨a⟩ := number (finite.either (finite_indices m.alphabet))
  let z : Chain A := ⟨p,input,out,m,s,a⟩
  exact ⟨z.machine,fun _ _ _ => rfl,fun _ _ _ _ => z.reading⟩

end ThreeRows.Bounded.Tableau.TapeMachine
