import Std

/-!
The linear certificate in a finite four-slot incidence system. In a loopless
quartic multigraph take E to be its distinguishable edges and list each
vertex's four incident edges in any order. A circuit is a support-minimal
nonempty even edge set. This definition also handles parallel edges.
-/
namespace Quartic

abbrev Chain (E : Type) := E → Bool
structure System (V E : Type) where
  edges : List E
  covers : ∀ e, e ∈ edges
  slot : V → Fin 4 → E

variable {V E : Type}
def even4 (a b c d : Bool) := ((a ^^ b) ^^ c) ^^ d
def coords (a b c : Bool) := (a ^^ b, a ^^ c)
def wedge (a b : Bool × Bool) := (a.1 && b.2) ^^ (a.2 && b.1)
def Within (a b : Chain E) : Prop := ∀ e, a e = true → b e = true
def apart (a b : Chain E) : Prop := ∀ e, a e = true → b e = false
def neg (a : Chain E) : Chain E := fun e => !(a e)
def plus (a b : Chain E) : Chain E := fun e => a e ^^ b e
def zero : Chain E := fun _ => false
def total : Chain E := fun _ => true
def weight (es : List E) (a : Chain E) : Nat := (es.filter a).length

namespace System
variable (G : System V E)

def Even (x : Chain E) : Prop := ∀ v, even4 (x (G.slot v 0)) (x (G.slot v 1))
    (x (G.slot v 2)) (x (G.slot v 3)) = false

def atSite (x : Chain E) (v : V) : Bool × Bool :=
  coords (x (G.slot v 0)) (x (G.slot v 1)) (x (G.slot v 2))

def Circuit (x : Chain E) : Prop :=
  G.Even x ∧ x ≠ zero ∧ ∀ y, G.Even y → Within y x → y ≠ zero → y = x

/-- A finite disjoint union of balanced circuits. -/
inductive Partition (h : Chain E → Bool) : Chain E → Prop where
  | empty : Partition h zero
  | single {x} : G.Circuit x → h x = false → Partition h x
  | join {x y} : apart x y → Partition h x → Partition h y → Partition h (plus x y)

def onto (sites : List V) : Prop :=
  ∀ z : V → Bool × Bool, ∃ x, G.Even x ∧ ∀ v ∈ sites, G.atSite x v = z v

def sum (x : Chain E) (z : V → Bool × Bool) : List V → Bool
  | [] => false
  | v :: rest => wedge (z v) (G.atSite x v) ^^ sum x z rest

def represented (sites : List V) (h : Chain E → Bool) : Prop :=
  ∃ z, ∀ x, G.Even x → h x = G.sum x z sites

private theorem localPart :
    ∀ a b c d i j k l : Bool, even4 a b c d = false → even4 i j k l = false →
      (i = true → a = true) → (j = true → b = true) →
      (k = true → c = true) → (l = true → d = true) →
      wedge (coords a b c) (coords i j k) = false := by decide

private theorem boolFacts :
    (∀ a b : Bool, (a = true → b = true) → (a && b) = a) ∧
    (∀ a b : Bool, (a = true → b = true) → (b ^^ a) = true → b = true) ∧
    (∀ a b : Bool, (a = true → b = true) → (b ^^ a) = b → a = false) ∧
    (∀ a b : Bool, (a = true → b = true) → a = true → (b ^^ a) = false) ∧
    (∀ a b : Bool, (a ^^ (b ^^ a)) = b) ∧
    (∀ a : Bool, (a ^^ !a) = true) := by decide

private theorem xorEven :
    ∀ a b c d i j k l : Bool, even4 a b c d = false → even4 i j k l = false →
      even4 (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) = false := by decide

theorem plusEven {x y : Chain E} (a : G.Even x) (b : G.Even y) :
    G.Even (plus x y) :=
  fun v => xorEven _ _ _ _ _ _ _ _ (a v) (b v)

private theorem decrease {x y : Chain E} (sub : Within x y) (different : x ≠ y) :
    weight G.edges x < weight G.edges y :=
  let he : (fun a => x a && y a) = x := funext (fun a => boolFacts.1 _ _ (sub a))
  let heq : (G.edges.filter y).filter x = G.edges.filter x :=
    List.filter_filter.trans (congrArg (fun p => G.edges.filter p) he)
  let le : (G.edges.filter x).Sublist (G.edges.filter y) :=
    heq ▸ (List.filter_sublist (p := x) (l := G.edges.filter y))
  Nat.lt_of_le_of_ne le.length_le (fun eq =>
    let same := le.eq_of_length_le (Nat.le_of_eq eq.symm)
    different (funext (fun a => Bool.eq_iff_iff.mpr ⟨sub a, fun h =>
      let mem : a ∈ G.edges.filter y := List.mem_filter.mpr ⟨G.covers a,h⟩
      (List.mem_filter.mp (show a ∈ G.edges.filter x from same.symm ▸ mem)).2⟩)))

variable {G : System V E}

private theorem inside {x y : Chain E} (ex : G.Even x) (ey : G.Even y)
    (sub : Within y x) (v : V) :
    wedge (G.atSite x v) (G.atSite y v) = false :=
  localPart _ _ _ _ _ _ _ _ (ex v) (ey v) (sub _) (sub _) (sub _) (sub _)

private theorem balanced {h : Chain E → Bool} {z : V → Bool × Bool}
    {sites : List V} {x y : Chain E} (ex : G.Even x) (ey : G.Even y)
    (sub : Within y x) (lab : ∀ v ∈ sites, G.atSite x v = z v)
    (rep : ∀ w, G.Even w → h w = G.sum w z sites) : h y = false :=
  let rec vanish (vs : List V) (localEq : ∀ v ∈ vs, G.atSite x v = z v) :
      G.sum y z vs = false :=
    match vs with
    | [] => rfl
    | v :: rest =>
      let e : wedge (z v) (G.atSite y v) = false :=
        localEq v (.head _) ▸ inside ex ey sub v
      congr (congrArg Bool.xor e) (vanish rest (fun u hu => localEq u (.tail _ hu)))
  (rep y ey).trans (vanish sites lab)

theorem partitionOf {h : Chain E → Bool} {x : Chain E}
    (ex : G.Even x) (bal : ∀ y, G.Even y → Within y x → h y = false) :
    G.Partition h x :=
  Nat.strongRecOn (motive := fun n => ∀ t, weight G.edges t = n →
      G.Even t → Within t x → G.Partition h t) (weight G.edges x)
    (fun _ ih t eq et tx =>
      Classical.byCases
        (fun iz : t = zero => iz.symm ▸ Partition.empty)
        (fun nz : t ≠ zero =>
          Classical.byCases
            (fun has : ∃ y, G.Even y ∧ Within y t ∧ y ≠ zero ∧ y ≠ t =>
              has.elim (fun y hy =>
                let cut := hy.2.1
                let z := plus t y
                let zt : Within z t := fun e => boolFacts.2.1 _ _ (cut e)
                let smaller : z ≠ t := fun ht =>
                  hy.2.2.1 (funext (fun e => boolFacts.2.2.1 _ _ (cut e) (congrFun ht e)))
                let left := ih _ (eq ▸ G.decrease cut hy.2.2.2) y rfl hy.1
                    (fun e v => tx e (cut e v))
                let right := ih _ (eq ▸ G.decrease zt smaller) z rfl
                    (G.plusEven et hy.1) (fun e v => tx e (zt e v))
                let disj : apart y z := fun e => boolFacts.2.2.2.1 _ _ (cut e)
                let add : plus y z = t := funext (fun e => boolFacts.2.2.2.2.1 (y e) (t e))
                add ▸ Partition.join disj left right))
            (fun none : ¬∃ y, G.Even y ∧ Within y t ∧ y ≠ zero ∧ y ≠ t =>
              Partition.single ⟨et,nz, fun y ey yt ny =>
                Classical.byContradiction (fun ne => none ⟨y,ey,yt,ny,ne⟩)⟩ (bal t et tx))))
    x rfl ex (fun _ h => h)

private theorem allEven : G.Even total := fun _ => rfl

theorem complementEven {x : Chain E} (ex : G.Even x) : G.Even (neg x) :=
  let e : plus x total = neg x :=
    funext (fun t => Bool.xor_true (x t))
  e ▸ G.plusEven ex allEven

private theorem sameSites (x : Chain E) (v : V) :
    G.atSite (neg x) v = G.atSite x v :=
  Prod.ext (Bool.not_xor_not _ _) (Bool.not_xor_not _ _)

/-- The central rank implication. The conclusion exhibits two layers.
Every circuit in either layer, even if not used by the displayed partition,
has sign zero. -/
theorem layers {sites : List V} {z : V → Bool × Bool}
    {h : Chain E → Bool} (u : G.onto sites)
    (r : ∀ y, G.Even y → h y = G.sum y z sites) :
    ∃ x, G.Even x ∧ (∀ v ∈ sites, G.atSite x v = z v) ∧
          (∀ y, G.Even y → Within y x → h y = false) ∧
          (∀ y, G.Even y → Within y (neg x) → h y = false) :=
  (u z).elim (fun x hx =>
    ⟨x,hx.1,hx.2,
      fun _ ey sub => balanced hx.1 ey sub hx.2 r,
      fun _ ey sub => balanced (complementEven hx.1) ey sub
        (fun v hv => (sameSites x v).trans (hx.2 v hv)) r⟩)

/-- Decomposition of the whole edge set for any signature in the span
of an independent family of sites. -/
theorem decomposition {sites : List V} {h : Chain E → Bool}
    (u : G.onto sites) (r : G.represented sites h) : G.Partition h total :=
  r.elim (fun _ rep =>
    (layers u rep).elim (fun x hx =>
      let disj : apart x (neg x) :=
        fun _ t => congrArg Bool.not t
      let union : plus x (neg x) = total :=
        funext (fun e => boolFacts.2.2.2.2.2 (x e))
      union ▸ Partition.join disj (partitionOf hx.1 hx.2.2.1)
        (partitionOf (complementEven hx.1) hx.2.2.2)))

end System
end Quartic
