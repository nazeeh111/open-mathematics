import Duality

/-!
The pairing test uses chains on the actual edge type, including
the variables of the restricted cycle space.
-/
namespace Quartic.System
noncomputable section
open Classical
variable {E V : Type} (G : System V E)

def Away (r : V) (y : Chain E) : Prop := ∀ i, y (G.slot r i) = false

def Closed (r : V) (y : Chain E) : Prop := G.Even y ∧ G.Away r y

def test (X : List V) (a b : Chain E) : Bool := G.sum b (G.atSite a) X

def adjusted (r : V) (h : Chain E → Bool) (y : Chain E) : Bool :=
  if G.Away r y then h y else false

variable {G} {r : V} {X : List V}

theorem closedSum {x y : Chain E} (hx : G.Closed r x) (hy : G.Closed r y) :
    G.Closed r (plus x y) := by
  exact ⟨G.plusEven hx.1 hy.1, fun i => by simp [plus,hx.2 i,hy.2 i]⟩

theorem sameTurn {q w : Chain E} (hw : G.Away r w) :
    G.atSite (plus q w) r = G.atSite q r := by
  simp [atSite,plus,hw 0,hw 1,hw 2]

theorem reverseTurn (x : Chain E) (v : V) :
    G.atSite (neg x) v = G.atSite x v :=
  Prod.ext (Bool.not_xor_not _ _) (Bool.not_xor_not _ _)

theorem twoAtRoot {x : Chain E} (hx : G.Even x)
    (hne : G.atSite x r ≠ (false,false)) : G.degree x r = 2 := by
  have eq : ∀ a b c d : Bool, even4 a b c d = false →
      coords a b c ≠ (false,false) → ([a,b,c,d].filter id).length = 2 := by decide
  exact eq _ _ _ _ (hx r) hne

theorem splittingTurn {x : Chain E} (hx : G.Even x)
    (hne : G.atSite x r ≠ (false,false)) :
    G.degree x r = 2 ∧ G.degree (neg x) r = 2 ∧
    G.atSite (neg x) r = G.atSite x r := by
  refine ⟨twoAtRoot hx hne,twoAtRoot (complementEven hx) ?_,reverseTurn x r⟩
  rwa [reverseTurn]

theorem zeroTest (X : List V) (b : Chain E) : G.test X zero b = false := by
  induction X with
  | nil => rfl
  | cons v vs ih =>
    change (wedge (G.atSite zero v) (G.atSite b v) ^^ G.test vs zero b) = false
    rw [ih]
    rfl

theorem commuteTest (X : List V) (a b : Chain E) :
    G.test X a b = G.test X b a := by
  have swap : ∀ u v : Bool × Bool, wedge u v = wedge v u := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    revert i j k l
    decide
  induction X with
  | nil => rfl
  | cons v vs ih =>
    change (wedge (G.atSite a v) (G.atSite b v) ^^ G.test vs a b) =
      (wedge (G.atSite b v) (G.atSite a v) ^^ G.test vs b a)
    rw [swap,ih]

theorem addTest (X : List V) (a b c : Chain E) :
    G.test X (plus a b) c = (G.test X a c ^^ G.test X b c) := by
  have shuffle : ∀ i j k l : Bool, (i ^^ j ^^ (k ^^ l)) = (i ^^ k ^^ (j ^^ l)) := by decide
  have step : ∀ i j k l m n : Bool, ∀ u : Bool × Bool,
      wedge (coords (i ^^ l) (j ^^ m) (k ^^ n)) u =
      (wedge (coords i j k) u ^^ wedge (coords l m n) u) := by
    rintro i j k l m n ⟨a,b⟩
    revert i j k l m n a b
    decide
  induction X with
  | nil => rfl
  | cons v vs ih =>
    change (wedge (G.atSite (plus a b) v) (G.atSite c v) ^^ G.test vs (plus a b) c) =
      ((wedge (G.atSite a v) (G.atSite c v) ^^ G.test vs a c) ^^
        (wedge (G.atSite b v) (G.atSite c v) ^^ G.test vs b c))
    rw [ih]
    simp only [atSite,plus,step]
    exact shuffle _ _ _ _

theorem linearTest (X : List V) (a : Chain E) : AdditiveOn (G.Closed r) (G.test X a) := by
  intro b c _ _
  rw [commuteTest X a (plus b c),addTest,commuteTest X b a,commuteTest X c a]

theorem subTest {x y : Chain E} (ex : G.Even x) (ey : G.Even y) (incl : Within y x) :
    G.test X x y = false := by
  have s : ∀ a b c d i j k l : Bool, even4 a b c d = false → even4 i j k l = false →
      (i = true → a = true) → (j = true → b = true) →
      (k = true → c = true) → (l = true → d = true) →
      wedge (coords a b c) (coords i j k) = false := by decide
  induction X with
  | nil => rfl
  | cons v vs ih =>
    have f : wedge (G.atSite x v) (G.atSite y v) = false :=
      s _ _ _ _ _ _ _ _ (ex v) (ey v) (incl _) (incl _) (incl _) (incl _)
    change (wedge (G.atSite x v) (G.atSite y v) ^^ G.test vs x y) = false
    rw [f,ih]; rfl

theorem offPartition (g : G.Graph) (X : List V)
    {x : Chain E} {h : Chain E → Bool} (ex : G.Even x)
    (rep : ∀ y, G.Closed r y → h y = G.test X x y) :
    G.CyclePartition (G.adjusted r h) x := by
  apply simplePartition g
  apply partitionOf ex
  intro y ey sub
  unfold adjusted
  split
  · rename_i aw
    exact (rep y ⟨ey,aw⟩).trans (subTest ex ey sub)
  · rfl

theorem pairedLayers (g : G.Graph) (X : List V)
    {x : Chain E} {h : Chain E → Bool} (ex : G.Even x)
    (rep : ∀ y, G.Closed r y → h y = G.test X x y) :
    G.CyclePartition (G.adjusted r h) x ∧ G.CyclePartition (G.adjusted r h) (neg x) ∧
    G.CyclePartition (G.adjusted r h) total := by
  have a := offPartition g X ex rep
  have e : G.atSite (neg x) = G.atSite x := funext (reverseTurn x)
  have b : G.CyclePartition (G.adjusted r h) (neg x) := by
    apply offPartition g X (complementEven ex)
    intro y hy
    rw [rep y hy,test,test,e]
  have dis : apart x (neg x) := fun _ hx => congrArg Bool.not hx
  have un : plus x (neg x) = total := funext (fun i =>
    (show ∀ a : Bool, (a ^^ !a) = true by decide) (x i))
  exact ⟨a,b,un ▸ CyclePartition.join dis a b⟩

end
end Quartic.System
