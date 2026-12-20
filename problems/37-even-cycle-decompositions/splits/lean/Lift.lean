import Split
import Exchange

/-!
The last step of the two-copy argument. The group data are
supplied as projections and tests on the original incidence system.
The geometric derivation of the data is in the manuscript.
-/
namespace Quartic.System
variable {V E I U H : Type} {G : System V E}

def OnSide (G : System V E) (p : V → Bool) (x : Chain E) (b : Bool) :=
  ∀ v, p v ≠ b → G.atSite x v = (false,false)

/-- A test on a quotient element u is f u for f in the dual H.
    dir x evaluates the embedded quotient on x. The predicate partOK
    records the additional relations at blocks of even size.
    The list in expand indexes the nonzero full-block summands.
    The final equality of bit sums is the projection to the
    quotient, evaluated by arbitrary dual elements. -/
structure GroupData (G : System V E) (h : Chain E → Bool)
    (p : V → Bool) (ev : H → U → Bool) (z : H)
    (cols : I → U) (side weight : I → Bool) where
  dir : Chain E → H
  partOK : Chain E → Prop
  zeroOn : ∀ x b, G.Even x → G.OnSide p x b → partOK x
  opposite : ∀ x b, G.Even x → G.OnSide p x b →
    ∀ i, side i ≠ b → ev (dir x) (cols i) = false
  expand : ∀ x b, G.Even x → G.OnSide p x b → partOK x → dir x = z →
    ∃ l : List I, (∀ i ∈ l, side i = b) ∧ h x = BitSum weight l ∧
      ∀ f, BitSum (fun i => ev f (cols i)) l = false

def pick (ev : H → U → Bool) (f : Bool → H) (column : Bool × U) :=
  ev (f column.1) column.2

def choices (cols : I → U) (side weight : I → Bool) (i : I) : (Bool × U) × Bool :=
  ((side i,cols i),weight i)

private theorem sumSame {f g : I → Bool} (l : List I) (eq : ∀ i ∈ l, f i = g i) :
    BitSum f l = BitSum g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [BitSum,BitSum,eq i (.head _),ih (fun k h => eq k (.tail i h))]

variable {h : Chain E → Bool} {p : V → Bool}
    {ev : H → U → Bool} {z : H}
    {cols : I → U} {side charges : I → Bool}

theorem bothDirections (data : GroupData G h p ev z cols side charges)
    (zeroEval : ∀ v, ev z v = false)
    (span : Exchange.spans (pick ev) (fun _ => z) (choices cols side charges))
    (x : Chain E) (b : Bool) (even : G.Even x) (whereX : G.OnSide p x b) :
    data.dir x = z := by
  let f : Bool → H := fun j => if j = b then z else data.dir x
  have kernel (i) : pick ev f (choices cols side charges i).1 = false := by
    change ev (f (side i)) (cols i) = false
    by_cases e : side i = b
    · simpa only [f,ite_eq_left e] using zeroEval (cols i)
    · simpa only [f,ite_eq_right e] using data.opposite x b even whereX i e
  have k := congrFun (span f kernel) (!b)
  cases b <;> simpa [f] using k

theorem projectionSplit (data : GroupData G h p ev z cols side charges)
    (zeroEval : ∀ v, ev z v = false)
    (span : Exchange.spans (pick ev) (fun _ => z) (choices cols side charges))
    (f : Bool → H) (consistent : Exchange.fits (pick ev) (choices cols side charges) f) :
    G.Split p h := by
  intro c x even nil
  have pos : G.OnSide p x (!c) := by
    intro v ne
    exact nil v ((show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ ne)
  have d := bothDirections data zeroEval span x (!c) even pos
  obtain ⟨l,labels,w,ann⟩ := data.expand x (!c) even pos (data.zeroOn x (!c) even pos) d
  rw [w,← ann (f (!c))]
  apply sumSame
  intro i mem
  rw [← labels i mem]
  exact (consistent i).symm

theorem groupedCycles {vs : List V} (list : Listing vs) (graph : G.Graph)
    (lin : AdditiveOn G.Even h) (data : GroupData G h p ev z cols side charges)
    (zeroEval : ∀ v, ev z v = false)
    (span : Exchange.spans (pick ev) (fun _ => z) (choices cols side charges))
    (f : Bool → H) (consistent : Exchange.fits (pick ev) (choices cols side charges) f) :
    G.CyclePartition h total :=
  cyclesOfSplit list graph lin (projectionSplit data zeroEval span f consistent)

/-- For any successful selection the local images and complement
    relations must be realizable on the original incidence system.
    This assumption is independent of the parity condition. -/
theorem chooseAndLift [DecidableEq I] {vs : List V} (list : Listing vs)
    (graph : G.Graph) (lin : AdditiveOn G.Even h)
    (zeroEval : ∀ v, ev z v = false) (add : H → H → H)
    (linear : ∀ f g u, ev (add f g) u = (ev f u ^^ ev g u))
    (allow : I → (Bool × U) × Bool → Prop)
    (first second : I → (Bool × U) × Bool)
    (legal₁ : ∀ i, allow i (first i)) (legal₂ : ∀ i, allow i (second i))
    (f : Bool → H) (fits : Exchange.fits (pick ev) first f)
    (wide : Exchange.spans (pick ev) (fun _ => z) second)
    (indexes : List I) (all : ∀ i, i ∈ indexes)
    (realize : ∀ y : I → (Bool × U) × Bool, (∀ i, allow i (y i)) →
       ∃ labels : V → Bool, Nonempty (GroupData G h labels ev z
         (fun i => (y i).1.2) (fun i => (y i).1.1) (fun i => (y i).2))) :
    G.CyclePartition h total := by
  obtain ⟨y,g,ok,consistent,spans⟩ := Exchange.simultaneous
    (pick ev) (fun _ => z) (fun a b j => add (a j) (b j))
    (fun a b v => linear (a v.1) (b v.1) v.2) allow first second
    legal₁ legal₂ f fits wide indexes (fun i _ => all i)
  obtain ⟨labels,⟨data⟩⟩ := realize y ok
  exact groupedCycles list graph lin data zeroEval spans g consistent

end Quartic.System
