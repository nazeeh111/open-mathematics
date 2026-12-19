import Alignment

/-!
A request with two distinguished entries. A primary P hides the tag of
the secondary entry, but the joint word is still written in full. The
test is on the word and its common physical locations, even for a pair
of assignments with different tags.

This supplies the joint-word obligation in Delay.Tree.Local. The
row-comparison and placement hypotheses must be verified separately.
-/
namespace C7.Coupled
open C7.Delay
set_option maxHeartbeats 3000000

inductive State where
  | p | qp | qq
  deriving DecidableEq

/-- False denotes role P. True denotes role Q. -/
def classify : Bool → Bool → State
  | false, _ => .p
  | true, false => .qp
  | true, true => .qq

/-- The argument selects the primary (false) or secondary (true) slot. -/
def visible : State → Bool → Option Bool
  | .p, false => some false
  | .p, true => none
  | .qp, false => some true
  | .qp, true => some false
  | .qq, _ => some true

theorem visible_classify (a b : Bool) :
    visible (classify a b) false = some a ∧
    visible (classify a b) true = (if a then some b else none) := by
  cases a <;> cases b <;> decide

theorem two_cases (a b : State) :
    Opposite (visible a) (visible b) ↔ a ≠ b := by
  constructor
  · rintro ⟨i,u,v,h,g,ne⟩ rfl
    exact ne (Option.some.inj (h.symm.trans g))
  · intro ne
    cases a <;> cases b <;> first
      | exact False.elim (ne rfl)
      | exact ⟨false,false,true,rfl,rfl,by decide⟩
      | exact ⟨false,true,false,rfl,rfl,by decide⟩
      | exact ⟨true,false,true,rfl,rfl,by decide⟩
      | exact ⟨true,true,false,rfl,rfl,by decide⟩

variable {E : Type}

/-- The weights can already contain prices or parent multiplicities. -/
def charge (pay : E → Nat) (cond : E → Bool) (s : List E) : Nat :=
  ((s.filter cond).map pay).sum

theorem partition (pay : E → Nat) (a b : E → Bool) (s : List E) :
    let raw := fun u v : Bool => charge pay (fun x => (a x == u) && (b x == v)) s
    let cost := fun h : State => charge pay (fun x => decide (classify (a x) (b x) = h)) s
    cost .p = raw false false + raw false true ∧
    cost .qp = raw true false ∧ cost .qq = raw true true ∧
    cost .p + cost .qp + cost .qq = (s.map pay).sum := by
  dsimp only
  induction s with
  | nil => simp [charge]
  | cons x s ih =>
    cases ha : a x <;> cases hb : b x <;>
      simp [charge,ha,hb,classify] at ih ⊢ <;> omega

/-- Indices distinguish whole joint words. A single request can use
    a label constant at none on the secondary field. For a paired
    request use visible (classify a b). -/
structure Book where
  length : Nat
  size : Nat
  label : Fin size → Bool → Option Bool
  word : Fin size → Fin length → Option (Fin 7)
  valid : ∀ x y, x ≠ y → Tree.gap (word x) (word y)

variable {d : Nat}

/-- Only specified letters have to be in the final word. -/
def Written (b : Book) (j : Fin b.size) (pos : Fin b.length → Fin d)
    (out : Fin d → Option (Fin 7)) : Prop :=
  ∀ i v, b.word j i = some v → out (pos i) = some v

theorem joint_gap {b : Book} {x y : Fin b.size} {pos : Fin b.length → Fin d}
    {u v : Fin d → Option (Fin 7)} (wu : Written b x pos u)
    (wv : Written b y pos v) (neq : x ≠ y) : Tree.gap u v := by
  obtain ⟨i,a,c,p,q,far⟩ := b.valid x y neq
  exact ⟨pos i,a,c,wu i a p,wv i c q,far⟩

theorem read_joint {b : Book} {x y : Fin b.size} {pos : Fin b.length → Fin d}
    {u v : Fin d → Option (Fin 7)} (wu : Written b x pos u)
    (wv : Written b y pos v) (near : ¬ Tree.gap u v) : x = y :=
  Classical.byContradiction (fun ne => near (joint_gap wu wv ne))

variable {A N C R L I O : Type} {T : Tree A N C R (L × Bool) I O}
    {out : A → Fin d → Option (Fin 7)}

/-- An address includes the side, primary slot and policy. The code
    is fixed by the common schedule. Parent positions may also depend
    on the node input. -/
structure Routed (T : Tree A N C R (L × Bool) I O)
    (out : A → Fin d → Option (Fin 7)) where
  code : N → C → L → Book
  pos : ∀ n c l, I → Fin (code n c l).length → Fin d
  fill : ∀ x n c l field a, T.req (T.row x n c) (l,field) = some a →
    ∃ j, (code n c l).label j field = some a ∧
      Written (code n c l) j (pos n c l (T.input x n)) (out x)

theorem joint (h : Routed T out) (x y : A) (n : N) (c : C)
    (same : T.input x n = T.input y n)
    (diff : Opposite (T.req (T.row x n c)) (T.req (T.row y n c))) :
    Tree.gap (out x) (out y) := by
  obtain ⟨⟨l,i⟩,p,q,xp,yq,ne⟩ := diff
  obtain ⟨a,fa,wa⟩ := h.fill x n c l i p xp
  obtain ⟨b,fb,wb⟩ := h.fill y n c l i q yq
  rw [same] at wa
  apply joint_gap wa wb
  intro eq
  rw [eq] at fa
  exact ne (Option.some.inj (fa.symm.trans fb))

#print axioms C7.Coupled.visible_classify
#print axioms C7.Coupled.two_cases
#print axioms C7.Coupled.partition
#print axioms C7.Coupled.joint_gap
#print axioms C7.Coupled.read_joint
#print axioms C7.Coupled.joint
end C7.Coupled
