import Folds

/-! Paired cuts. Counting the pairs supported in a mask modulo three. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E : Type}

structure Label (G : System V E) where
  a : Chain E
  b : Chain E
  l : Cut G a
  r : Cut G b

variable {G : System V E}

private theorem cutzero (G : System V E) : Cut G zero := by
  intro z _
  have h (es : List E) : BitSum (meet zero z) es = false := by
    induction es with
    | nil => rfl
    | cons i t ih => rw [BitSum,ih]; rfl
  exact h _

def blank (G : System V E) : Label G := ⟨zero,zero,cutzero G,cutzero G⟩
def merge (x y : Label G) : Label G :=
  ⟨plus x.a y.a,plus x.b y.b,plusCut x.l y.l,plusCut x.r y.r⟩
def rot (x : Label G) : Label G :=
  ⟨x.b,plus x.a x.b,x.r,plusCut x.l x.r⟩

theorem same {x y : Label G} (l : ∀ i, x.a i = y.a i) (r : ∀ i, x.b i = y.b i) :
    x = y := by
  have a := funext l
  have b := funext r
  cases x
  cases y
  simp only at a b
  cases a
  cases b
  rfl

theorem undo (x y : Label G) : merge x (merge x y) = y := by
  apply same <;> intro i <;> simp [merge,plus]

theorem three (x : Label G) : rot (rot (rot x)) = x := by
  apply same
  · intro i
    exact (show ∀ a b : Bool, (b ^^ (a ^^ b)) = a by decide) (x.a i) (x.b i)
  · intro i
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ (b ^^ (a ^^ b))) = b by decide) (x.a i) (x.b i)

def vanishes (m : Chain E) (x : Label G) : Prop :=
  ∀ i, m i = true → x.a i = false ∧ x.b i = false

theorem vanRot (m : Chain E) (x : Label G) : vanishes m (rot x) ↔ vanishes m x := by
  have h : ∀ a b : Bool, (b = false ∧ (a ^^ b) = false) ↔
                          (a = false ∧ b = false) := by decide
  exact ⟨fun H i hi => (h _ _).mp (H i hi), fun H i hi => (h _ _).mpr (H i hi)⟩

def num (L : List (Label G)) (m : Chain E) : Int := Z L (fun x => ind (vanishes m x))

/-- Select two members of each nonzero triple using the first
nonzero edge in the listing. -/
def chooseFirst (x : Label G) : List E → Int
  | [] => 0
  | i :: t => if x.a i then 1 else if x.b i then 0 else chooseFirst x t

/-- In the order-three rotation a first nonzero edge is visited with
coordinates (10), (01) and (11). Each nonzero orbit contributes twice with this
particular test. -/
theorem firstSum (x : Label G) (es : List E) :
    chooseFirst x es + chooseFirst (rot x) es + chooseFirst (rot (rot x)) es =
      if (∀ i ∈ es, x.a i = false ∧ x.b i = false) then 0 else 2 := by
  induction es with
  | nil => simp [chooseFirst]
  | cons i t ih =>
    have h : (∀ j ∈ i :: t, x.a j = false ∧ x.b j = false) ↔
        (x.a i = false ∧ x.b i = false) ∧ (∀ j ∈ t, x.a j = false ∧ x.b j = false) := by
      simp
    simp only [h,chooseFirst]
    cases a : x.a i <;> cases b : x.b i <;>
      simp [rot,plus,a,b] at ih ⊢
    exact ih

theorem modThree {L : List (Label G)} (l : Listing L) (m : Chain E) :
    3 ∣ num L m - 1 := by
  let w := fun x : Label G => ind (vanishes m x) * chooseFirst x G.edges
  have e : ∀ x : Label G, w x + w (rot x) + w (rot (rot x)) =
      2 * ind (vanishes m x) + - (2 * ind (x = blank G)) := by
    intro x
    have z : (∀ i ∈ G.edges, x.a i = false ∧ x.b i = false) ↔ x = blank G := by
      constructor
      · intro h
        exact same (fun i => (h i (G.covers i)).1) (fun i => (h i (G.covers i)).2)
      · rintro rfl i _
        exact ⟨rfl,rfl⟩
    unfold w
    simp only [vanRot,←Int.mul_add,firstSum,z]
    by_cases a : x = blank G
    · subst x
      have b : vanishes m (blank G) := fun _ _ => ⟨rfl,rfl⟩
      simp [ind,b]
    · simp [ind,a,Int.mul_comm]
  have s := zeq L e
  have k := zchange l rot (fun x => rot (rot x)) three three w
  have j := zchange l (fun x => rot (rot x)) rot three three w
  rw [zadd,zadd,k,j,zadd,zneg,zmul,zmul,zOne l] at s
  unfold num
  omega

end
end Quartic.Counting
