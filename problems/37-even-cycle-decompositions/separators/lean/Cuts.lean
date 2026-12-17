import Duality

/-!
Three bipartite even layers from two binary cuts. A cut is specified
algebraically by vanishing on the even edge sets. The result uses the
entire four-slot graph and concludes with an actual CyclePartition.
-/
namespace Quartic
open _root_.Quartic.System
noncomputable section
open Classical
variable {V E : Type}

def meet (x y : Chain E) : Chain E := fun e => x e && y e

def prodBit (es : List E) (x y : Chain E) : Bool := BitSum (meet x y) es

def Cut (G : System V E) (x : Chain E) : Prop :=
  ∀ z, G.Even z → prodBit G.edges x z = false

theorem addSum (es : List E) (x y : Chain E) :
    BitSum (plus x y) es = (BitSum x es ^^ BitSum y es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [BitSum,ih,BitSum,BitSum]
    exact (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide)
      (x e) (y e) (BitSum x es) (BitSum y es)

theorem plusCut {G : System V E} {a b : Chain E} (ha : Cut G a) (hb : Cut G b) :
    Cut G (plus a b) := by
  intro z hz
  have e : meet (plus a b) z = plus (meet a z) (meet b z) :=
    funext fun i =>
      (show ∀ s t u : Bool, ((s ^^ t) && u) = ((s && u) ^^ (t && u)) by decide) (a i) (b i) (z i)
  have h1 := ha z hz
  have h2 := hb z hz
  unfold prodBit at h1 h2 ⊢
  rw [e,addSum,h1,h2]
  rfl

private def flipAll (x : Chain E) (b : Bool) : Chain E := fun e => x e ^^ b

private theorem addFlip (x y : Chain E) (b c : Bool) :
    plus (flipAll x b) (flipAll y c) = flipAll (plus x y) (b ^^ c) :=
  funext fun i =>
    (show ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _

/-- An elementary double-orthogonal argument. If the full set is
absent, express the indicator of its coset by an edge functional. -/
theorem allMem (es : List E) (l : Listing es) (K : Chain E → Prop) (z : K zero)
    (add : ∀ x y, K x → K y → K (plus x y))
    (h : ∀ q, (∀ x, K x → prodBit es q x = false) → BitSum q es = false) :
    K total := by
  apply Classical.byContradiction
  intro miss
  let J := fun x : Chain E => ∃ b, K (flipAll x b)
  let tag := fun x : Chain E => if K x then false else true
  have unique (x : Chain E) (b : Bool) (hx : K (flipAll x b)) : tag x = b := by
    cases b with
    | false =>
      have e : flipAll x false = x := funext fun i => Bool.xor_false _
      rw [e] at hx
      exact ite_eq_left hx
    | true =>
      have no : ¬ K x := by
        intro hx'
        have y := add _ _ hx' hx
        have e : plus x (flipAll x true) = total :=
          funext fun i => (show ∀ a : Bool, (a ^^ (a ^^ true)) = true by decide) (x i)
        exact miss (e ▸ y)
      exact ite_eq_right no
  have closed : ∀ x y, J x → J y → J (plus x y) := by
    rintro x y ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨_, addFlip x y b c ▸ add _ _ hb hc⟩
  have lin : AdditiveOn J tag := by
    rintro x y ⟨b,hb⟩ ⟨c,hc⟩
    rw [unique _ _ hb,unique _ _ hc]
    exact unique _ _ (addFlip x y b c ▸ add _ _ hb hc)
  have vanish : ∀ x, J x → (∀ i ∈ es, x i = false) → tag x = false := by
    intro x _ eq
    have e : x = zero := funext fun i => eq i (l.all i)
    subst x
    exact ite_eq_left z
  obtain ⟨q,w⟩ := annihilator J closed es l.once (fun i x => x i)
    (fun _ _ _ _ _ => rfl) tag lin vanish
  have kill : ∀ x, K x → prodBit es q x = false := by
    intro x hx
    have e : flipAll x false = x := funext fun i => Bool.xor_false _
    exact (w x ⟨false,e.symm ▸ hx⟩).symm.trans (ite_eq_left hx)
  have tot : J total := ⟨true,z⟩
  have e : tag total = BitSum q es := by
    rw [w total tot]
    simp [total]
  have eq : (true : Bool) = false := (show tag total = true from ite_eq_right miss).symm.trans
    (e.trans (h q kill))
  contradiction

def Image2 (G : System V E) (a b x : Chain E) : Prop :=
  ∃ u v, G.Even u ∧ G.Even v ∧ x = plus (meet a u) (meet b v)

def GoodPair (G : System V E) (a b : Chain E) : Prop :=
  ∀ q, Cut G (meet q a) → Cut G (meet q b) → BitSum q G.edges = false

private theorem imageAdd (G : System V E) (a b : Chain E) :
    ∀ x y, Image2 G a b x → Image2 G a b y → Image2 G a b (plus x y) := by
  rintro _ _ ⟨u,v,e,f,rfl⟩ ⟨p,q,r,s,rfl⟩
  refine ⟨plus u p,plus v q,G.plusEven e r,G.plusEven f s,funext fun i => ?_⟩
  exact (show ∀ a b u v p q : Bool,
    ((a && u) ^^ (b && v) ^^ ((a && p) ^^ (b && q))) =
    ((a && (u ^^ p)) ^^ (b && (v ^^ q))) by decide) (a i) (b i) (u i) (v i) (p i) (q i)

/-- The fixed-potential parity condition supplies two binary flows. -/
theorem getFlows {G : System V E} (l : Listing G.edges) {a b : Chain E}
    (good : GoodPair G a b) : Image2 G a b total := by
  have zz : G.Even zero := fun _ => rfl
  have z : Image2 G a b zero := by
    refine ⟨zero,zero,zz,zz,funext fun i => ?_⟩
    simp [plus,meet,zero]
  apply allMem G.edges l (Image2 G a b) z (imageAdd G a b)
  intro q kill
  apply good q
  · intro x hx
    have e : meet q (plus (meet a x) (meet b zero)) = meet (meet q a) x :=
      funext fun i => (show ∀ a b c d : Bool,
        (a && ((b && c) ^^ (d && false))) = (a && b && c) by decide) (q i) (a i) (x i) (b i)
    unfold prodBit
    rw [←e]
    exact kill _ ⟨x,zero,hx,zz,rfl⟩
  · intro x hx
    have e : meet q (plus (meet a zero) (meet b x)) = meet (meet q b) x :=
      funext fun i => (show ∀ a b c d : Bool,
        (a && ((d && false) ^^ (b && c))) = (a && b && c) by decide) (q i) (b i) (x i) (a i)
    unfold prodBit
    rw [←e]
    exact kill _ ⟨zero,x,zz,hx,rfl⟩

private theorem layer {G : System V E} {a u : Chain E}
    (c : Cut G a) (hu : G.Even u) (sub : Within u a) :
    G.Partition (fun x => BitSum x G.edges) u := by
  apply partitionOf hu
  intro y ey hy
  have eq : meet a y = y := by
    funext i
    cases h : y i with
    | false => simp [meet,h]
    | true => simp [meet,h,sub i (hy i h)]
  have z := c y ey
  rw [prodBit,eq] at z
  exact z

private theorem localRules : ∀ a b u v : Bool, ((a && u) ^^ (b && v)) = true →
    ((!v) = true → a = true) ∧ ((!u) = true → b = true) ∧
    ((!(u ^^ v)) = true → (a ^^ b) = true) ∧
    ((!v) = true → (!u) = false) ∧
    (((!v) ^^ (!u)) = true → (!(u ^^ v)) = false) ∧
    (((!v) ^^ (!u) ^^ (!(u ^^ v))) = true) := by decide

/-- A solution gives simple cycles of even listed weight. The
weight counts each occurrence in the edge list. This is ordinary
length when the list has no repeats, as required by cutPartition. -/
theorem flowPartition {G : System V E} (g : G.Graph) {a b : Chain E}
    (p : Cut G a) (q : Cut G b) (solution : Image2 G a b total) :
    G.CyclePartition (fun x => BitSum x G.edges) total := by
  obtain ⟨u,v,r,s,eq⟩ := solution
  have rule (i : E) := localRules (a i) (b i) (u i) (v i) (congrFun eq.symm i)
  have left := layer p (complementEven s) (fun i => (rule i).1)
  have right := layer q (complementEven r) (fun i => (rule i).2.1)
  have last := layer (plusCut p q) (complementEven (G.plusEven r s))
    (fun i => (rule i).2.2.1)
  have sep : apart (neg v) (neg u) := fun i => (rule i).2.2.2.1
  have off : apart (plus (neg v) (neg u)) (neg (plus u v)) :=
    fun i => (rule i).2.2.2.2.1
  have whole : plus (plus (neg v) (neg u)) (neg (plus u v)) = total :=
    funext fun i => (rule i).2.2.2.2.2
  have out := Partition.join off (Partition.join sep left right) last
  rw [whole] at out
  exact simplePartition g out

theorem cutPartition {G : System V E} (g : G.Graph) (l : Listing G.edges)
    {a b : Chain E} (p : Cut G a) (q : Cut G b) (good : GoodPair G a b) :
    G.CyclePartition (fun x => BitSum x G.edges) total :=
  flowPartition g p q (getFlows l good)

theorem parityLength (es : List E) (x : Chain E) :
    BitSum x es = false ↔ weight es x % 2 = 0 := by
  induction es with
  | nil => simp [weight,BitSum]
  | cons e es ih =>
    rw [BitSum,weight,List.filter_cons]
    unfold weight at ih
    cases hx : x e <;> cases hs : BitSum x es <;> simp [hx,hs] at * <;> omega

end
end Quartic
