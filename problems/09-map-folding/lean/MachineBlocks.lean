import ClockedMachine

/-! Straight-line composition, tests and loops of finite control
fragments for a one-tape machine. An exit is a control location,
with no transition of its own. Time is global so successive blocks
use disjoint intervals of the same sequence of choices. -/
namespace ThreeRows.Bounded.Tableau
namespace TapeMachine

def FiniteList (A : Type) := ∃ l : List A, ∀ a, a ∈ l

variable {A B : Type}

theorem FiniteList.one : FiniteList Unit := ⟨[()],by simp⟩
theorem FiniteList.bit : FiniteList Bool := ⟨[false,true],by decide⟩

theorem FiniteList.image (h : FiniteList A) (f : A → B)
    (g : ∀ y, ∃ x, f x = y) : FiniteList B := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map f,fun y => ?_⟩
  obtain ⟨x,hx⟩ := g y
  exact List.mem_map.mpr ⟨x,hl x,hx⟩

theorem FiniteList.pair (u : FiniteList A) (v : FiniteList B) :
    FiniteList (A × B) := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨r,hr⟩ := v
  exact ⟨l.flatMap (fun a => r.map (Prod.mk a)),
    fun x => List.mem_flatMap.mpr ⟨x.1,hl _,List.mem_map.mpr ⟨x.2,hr _,rfl⟩⟩⟩

theorem FiniteList.either (u : FiniteList A) (v : FiniteList B) :
    FiniteList (Sum A B) := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨r,hr⟩ := v
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (a|b)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,hl _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,hr _,rfl⟩))

theorem FiniteList.maybe (h : FiniteList A) : FiniteList (Option A) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨none :: l.map some,?_⟩
  rintro (_ | a)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,hl _,rfl⟩)

structure Head (A : Type) where
  pos : Nat
  cells : Nat → A

def Head.see (x : Head A) := x.cells x.pos

def Head.change (x : Head A) (a : A) (d : Direction) : Head A :=
  ⟨move d x.pos,fun j => if j = x.pos then a else x.cells j⟩

theorem Head.same (x : Head A) (d : Direction) :
    x.change x.see d = ⟨move d x.pos,x.cells⟩ := by
  unfold Head.change Head.see
  congr
  funext i
  split <;> simp_all

structure Action (A Q : Type) where
  next : Option Q
  write : A
  way : Direction

structure Block (A : Type) where
  Q : Type
  finite : FiniteList Q
  start : Q
  step : Q → A → Bool → Action A Q

namespace Block

variable {p q : Block A} {s e : Option p.Q} {x y z : Head A}
variable {t u v d n : Nat} {b : Nat → Bool}

def tick (p : Block A) (s : p.Q) (x : Head A) (bit : Bool) : Option p.Q × Head A :=
  let a := p.step s x.see bit
  (a.next,x.change a.write a.way)

inductive Path (p : Block A) (b : Nat → Bool) :
    Nat → Option p.Q → Head A → Nat → Option p.Q → Head A → Prop
  | stop {t s x} : Path p b t s x t s x
  | go {t s x k y u e z} (h : p.tick s x (b t) = (k,y))
    (r : Path p b (t+1) k y u e z) : Path p b t (some s) x u e z

def Executes (p : Block A) (b : Nat → Bool) (t : Nat) (x : Head A) (d : Nat) (y : Head A) :=
  Path p b t (some p.start) x (t+d) none y

theorem Path.append {a : Option p.Q} (h : Path p b t s x u a y) (r : Path p b u a y v e z) :
    Path p b t s x v e z := by
  induction h with
  | stop => exact r
  | go f _ ih => exact .go f (ih r)

def liftLoc {Q R : Type} (f : Q → R) (endAt : Option R) : Option Q → Option R
  | none => endAt
  | some s => some (f s)

def Includes (p q : Block A) (f : p.Q → q.Q) (r : Option q.Q) :=
  ∀ s a b, q.step (f s) a b =
    let v := p.step s a b
    ⟨liftLoc f r v.next,v.write,v.way⟩

theorem Path.lift (h : Path p b t s x u e y)
    {f : p.Q → q.Q} {r : Option q.Q} (inc : Includes p q f r) :
    Path q b t (liftLoc f r s) x u (liftLoc f r e) y := by
  induction h with
  | stop => exact .stop
  | @go t s x k y u e z eq _ ih =>
    refine Path.go (s := f s) ?_ ih
    unfold tick at eq ⊢
    rw [inc]
    simp only [Prod.mk.injEq] at eq
    dsimp only
    rw [eq.1,eq.2]

def seq (p q : Block A) : Block A where
  Q := Sum p.Q q.Q
  finite := p.finite.either q.finite
  start := .inl p.start
  step s a b :=
    match s with
    | .inl i =>
      let m := p.step i a b
      ⟨liftLoc Sum.inl (some (.inr q.start)) m.next,m.write,m.way⟩
    | .inr i =>
      let m := q.step i a b
      ⟨liftLoc Sum.inr none m.next,m.write,m.way⟩

theorem Executes.seq (h : Executes p b t x d y) (r : Executes q b (t+d) y n z) :
    Executes (p.seq q) b t x (d+n) z := by
  have l : Includes p (p.seq q) Sum.inl (some (Sum.inr q.start)) := fun _ _ _ => rfl
  have k : Includes q (p.seq q) Sum.inr none := fun _ _ _ => rfl
  unfold Executes at *
  rw [← Nat.add_assoc]
  exact (h.lift l).append (r.lift k)

def ifThen (test : A → Bool) (p q : Block A) : Block A where
  Q := Option (Sum p.Q q.Q)
  finite := (p.finite.either q.finite).maybe
  start := none
  step s a b :=
    match s with
    | none => ⟨some (some (if test a then .inl p.start else .inr q.start)),a,.stay⟩
    | some (.inl i) =>
      let m := p.step i a b
      ⟨liftLoc (some ∘ Sum.inl) none m.next,m.write,m.way⟩
    | some (.inr i) =>
      let m := q.step i a b
      ⟨liftLoc (some ∘ Sum.inr) none m.next,m.write,m.way⟩

theorem Executes.yes {test : A → Bool} (g : test x.see = true)
    (h : Executes p b (t+1) x d y) :
    Executes (ifThen test p q) b t x (1+d) y := by
  have i : Includes p (ifThen test p q) (some ∘ Sum.inl) none := fun _ _ _ => rfl
  unfold Executes at *
  rw [← Nat.add_assoc]
  refine Path.go (s := (ifThen test p q).start) ?_ (h.lift i)
  change (some (some (if test x.see then _ else _)),x.change x.see .stay) = _
  rw [g,Head.same]
  rfl

theorem Executes.no {test : A → Bool} (g : test x.see = false)
    (h : Executes q b (t+1) x d y) :
    Executes (ifThen test p q) b t x (1+d) y := by
  have i : Includes q (ifThen test p q) (some ∘ Sum.inr) none := fun _ _ _ => rfl
  unfold Executes at *
  rw [← Nat.add_assoc]
  refine Path.go (s := (ifThen test p q).start) ?_ (h.lift i)
  change (some (some (if test x.see then _ else _)),x.change x.see .stay) = _
  rw [g,Head.same]
  rfl

def loop (test : A → Bool) (p : Block A) : Block A where
  Q := Option p.Q
  finite := p.finite.maybe
  start := none
  step s a b :=
    match s with
    | none => ⟨if test a then some (some p.start) else none,a,.stay⟩
    | some i =>
      let m := p.step i a b
      ⟨liftLoc some (some none) m.next,m.write,m.way⟩

theorem loop_done {test : A → Bool} (g : test x.see = false) :
    Executes (loop test p) b t x 1 x := by
  refine Path.go (s := (loop test p).start) ?_ Path.stop
  change ((if test x.see then _ else _),x.change x.see .stay) = _
  rw [g,Head.same]
  rfl

theorem loop_more {test : A → Bool} (g : test x.see = true)
    (h : Executes p b (t+1) x d y) (r : Executes (loop test p) b (t+(1+d)) y n z) :
    Executes (loop test p) b t x (1+d+n) z := by
  have i : Includes p (loop test p) some (some none) := fun _ _ _ => rfl
  unfold Executes at *
  rw [← Nat.add_assoc t 1 d] at r
  rw [← Nat.add_assoc t (1+d),← Nat.add_assoc t 1 d]
  refine Path.go (s := (loop test p).start) ?_ ((h.lift i).append r)
  change ((if test x.see then _ else _),x.change x.see .stay) = _
  rw [g,Head.same]
  rfl

end Block
end TapeMachine
end ThreeRows.Bounded.Tableau
