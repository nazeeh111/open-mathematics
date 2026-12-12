import Cycles

/-!
The two-layer characterization for four-slot incidence systems.
All edge vectors are total Bool-valued functions. The vertex list used
to form the duality pairing is required to list each vertex once.
-/

namespace Quartic
noncomputable section
open Classical

variable {V E : Type}

def BitSum (f : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => f v ^^ BitSum f vs

def AdditiveOn (K : Chain E → Prop) (h : Chain E → Bool) : Prop :=
  ∀ x y, K x → K y → h (plus x y) = (h x ^^ h y)

private theorem sumEq {f g : V → Bool} (vs : List V) (e : ∀ v ∈ vs, f v = g v) :
    BitSum f vs = BitSum g vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [BitSum,BitSum,e v (.head _),ih (fun u hu => e u (.tail v hu))]

private theorem sumXor (f g : V → Bool) (vs : List V) :
    BitSum (fun v => f v ^^ g v) vs = (BitSum f vs ^^ BitSum g vs) := by
  have shuffle : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by decide
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [BitSum, ih]
    apply shuffle

private theorem sumConst (vs : List V) :
    BitSum (fun _ => false) vs = false := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp only [BitSum, ih]; rfl

/-- If a binary form vanishes on the joint kernel, eliminate one
constraint at a time to express it as a sum of the given forms. -/
theorem annihilator (K : Chain E → Prop) (closed : ∀ x y, K x → K y → K (plus x y))
    (vs : List V) (once : vs.Nodup)
    (d : V → Chain E → Bool) (add : ∀ v, AdditiveOn K (d v))
    (h : Chain E → Bool) (linear : AdditiveOn K h)
    (vanish : ∀ x, K x → (∀ v ∈ vs, d v x = false) → h x = false) :
    ∃ c : V → Bool, ∀ x, K x → h x = BitSum (fun v => c v && d v x) vs := by
  induction vs generalizing h with
  | nil => exact ⟨fun _ => false, fun x hx => vanish x hx (by simp)⟩
  | cons v vs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp once
    have choose : ∃ b : Bool, ∀ x, K x → (∀ w ∈ vs, d w x = false) →
        h x = (b && d v x) := by
      by_cases hv : ∃ y, K y ∧ (∀ w ∈ vs, d w y = false) ∧ d v y = true
      · obtain ⟨y,ky,dy,one⟩ := hv
        refine ⟨h y, ?_⟩
        intro x kx dx
        cases e : d v x with
        | false =>
          rw [vanish x kx (by simpa only [List.forall_mem_cons] using And.intro e dx)]
          simp
        | true =>
          have eq := vanish (plus x y) (closed x y kx ky) (by
            rw [List.forall_mem_cons]
            refine ⟨?_, fun w hw => ?_⟩
            · rw [add v x y kx ky,e,one]; rfl
            · rw [add w x y kx ky,dx w hw,dy w hw]; rfl)
          rw [linear x y kx ky] at eq
          exact (show ∀ a b : Bool, (a ^^ b) = false → a = (b && true) by decide) _ _ eq
      · refine ⟨false, ?_⟩
        intro x kx dx
        have e : d v x = false := Bool.eq_false_iff.mpr (fun a => hv ⟨x,kx,dx,a⟩)
        rw [vanish x kx (by simpa only [List.forall_mem_cons] using And.intro e dx)]
        simp
    obtain ⟨b, prop⟩ := choose
    let h' := fun x => h x ^^ (b && d v x)
    have lin : AdditiveOn K h' := by
      intro x y kx ky
      simp only [h',linear x y kx ky,add v x y kx ky]
      exact (show ∀ a c b i j : Bool,
        (a ^^ c ^^ (b && (i ^^ j))) = (a ^^ (b && i) ^^ (c ^^ (b && j))) by decide) _ _ _ _ _
    obtain ⟨c,repr⟩ := ih unique h' lin (fun x hx dx => by
      simp only [h', prop x hx dx, Bool.xor_self])
    let a := fun u => if u = v then b else c u
    refine ⟨a, ?_⟩
    intro x hx
    have rest : BitSum (fun u => a u && d u x) vs = BitSum (fun u => c u && d u x) vs := by
      apply sumEq
      intro u hu
      have ne : u ≠ v := fun e => absent (e ▸ hu)
      simp only [a, ite_eq_right ne]
    rw [BitSum,rest,← repr x hx]
    simp only [a, ite_eq_left rfl,h']
    exact (show ∀ a b : Bool, a = (b ^^ (a ^^ b)) by decide) _ _

namespace System

variable {G : System V E}

structure Listing (vs : List V) : Prop where
  once : vs.Nodup
  all : ∀ v, v ∈ vs

def siteSum (G : System V E) (vs : List V) (z : V → Bool × Bool) (x : Chain E) : Bool :=
  BitSum (fun v => wedge (z v) (G.atSite x v)) vs

def TwoLayers (G : System V E) (h : Chain E → Bool) : Prop :=
  ∃ x, G.Even x ∧ (∀ y, G.Even y → Within y x → h y = false) ∧
                  (∀ y, G.Even y → Within y (neg x) → h y = false)

def TwoSpans (G : System V E) (vs : List V) (h : Chain E → Bool) : Prop :=
  ∃ (c : V → Bool) (z : V → Bool × Bool), ∀ x, G.Even x →
    h x = BitSum (fun v => c v && wedge (z v) (G.atSite x v)) vs ∧
    h x = BitSum (fun v => !c v && wedge (z v) (G.atSite x v)) vs

private def code (z : Bool × Bool) (p : Bool) (i : Fin 4) : Bool :=
  if i = 0 then p else if i = 1 then p ^^ z.1 else if i = 2 then p ^^ z.2
  else (p ^^ z.1) ^^ z.2

private def entry (G : System V E) (v : V) (x : Chain E) : Bool :=
  even4 (x (G.slot v 0)) (x (G.slot v 1)) (x (G.slot v 2)) (x (G.slot v 3))

private def term (G : System V E) (x : Chain E) (v : V) (a : Fin 4 → Bool) : Bool :=
  even4 (a 0 && x (G.slot v 0)) (a 1 && x (G.slot v 1))
        (a 2 && x (G.slot v 2)) (a 3 && x (G.slot v 3))

private def dot (G : System V E) (vs : List V) (a : V → Fin 4 → Bool) (x : Chain E) :=
  BitSum (fun v => G.term x v (a v)) vs

private def unitAt (e : E) : Chain E := fun f => if f = e then true else false

private theorem termAt {v : V} {e : E} {i : Fin 4} (g : G.Graph) (he : G.slot v i = e)
    (a : Fin 4 → Bool) : G.term (unitAt e) v a = a i := by
  have atSlot (j : Fin 4) : unitAt e (G.slot v j) = (if j = i then true else false) := by
    by_cases eq : j = i
    · subst j; simp [unitAt,he]
    · have hn : G.slot v j ≠ e := fun h => eq (g.injective v _ _ (h.trans he.symm))
      simp [unitAt,hn,eq]
  have fs : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  simp only [term,atSlot,even4]
  rcases fs i with rfl|rfl|rfl|rfl <;> simp

private theorem incidentSum {vs : List V} (l : Listing vs) (v : V) (b : Bool) :
    BitSum (fun u => if u = v then b else false) vs = b := by
  have all : ∀ ws : List V, ws.Nodup →
      BitSum (fun u => if u = v then b else false) ws = if v ∈ ws then b else false := by
    intro ws once
    induction ws with
    | nil => simp [BitSum]
    | cons w ws ih =>
      obtain ⟨absent,unique⟩ := List.nodup_cons.mp once
      rw [BitSum,ih unique]
      by_cases eq : w = v
      · subst w; simp [absent]
      · simp [eq,Ne.symm eq]
  rw [all vs l.once,ite_eq_left (l.all v)]

private theorem edgeDot {vs : List V} (l : Listing vs) (g : G.Graph)
    (a : V → Fin 4 → Bool) (v : V) (i : Fin 4) :
    ∃ w j, w ≠ v ∧ G.slot w j = G.slot v i ∧
       G.dot vs a (unitAt (G.slot v i)) = (a v i ^^ a w j) := by
  obtain ⟨w,ne,ends⟩ := g.other v i
  obtain ⟨j,ej⟩ := (ends w).mpr (.inr rfl)
  refine ⟨w,j,ne,ej,?_⟩
  let atV := fun u => if u = v then a v i else false
  let atW := fun u => if u = w then a w j else false
  have eq : G.dot vs a (unitAt (G.slot v i)) = BitSum (fun u => atV u ^^ atW u) vs := by
    apply sumEq
    intro u _
    by_cases isV : u = v
    · subst u; rw [termAt g (i:=i) rfl]; simp [atV,atW, Ne.symm ne]
    by_cases isW : u = w
    · subst u; rw [termAt g ej]; simp [atV,atW,ne]
    have miss (k : Fin 4) : G.slot u k ≠ G.slot v i :=
      fun h => ((ends u).mp ⟨k,h⟩).elim isV isW
    simp [term,unitAt,even4,miss,atV,atW,isV,isW]
  rw [eq,sumXor,incidentSum l v,incidentSum l w]

private theorem entryAdd (G : System V E) (v : V) :
    AdditiveOn (fun _ => True) (G.entry v) := by
  intro x y _ _
  exact (show ∀ a b c d i j k l : Bool,
      even4 (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) =
      (even4 a b c d ^^ even4 i j k l) by decide) _ _ _ _ _ _ _ _

private theorem termAdd (G : System V E) (x y : Chain E) (v : V) (a : Fin 4 → Bool) :
    G.term (plus x y) v a = (G.term x v a ^^ G.term y v a) := by
  have distribute : ∀ p a b : Bool,
      (p && (a ^^ b)) = ((p && a) ^^ (p && b)) := by decide
  simp only [term,plus,distribute]
  exact (show ∀ a b c d i j k l : Bool,
      even4 (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) =
      (even4 a b c d ^^ even4 i j k l) by decide) _ _ _ _ _ _ _ _

private theorem dotAdd (G : System V E) (vs : List V) (a : V → Fin 4 → Bool) :
    AdditiveOn (fun _ => True) (G.dot vs a) := by
  intro x y _ _
  unfold dot
  rw [← sumXor]
  apply sumEq
  exact fun v _ => termAdd G x y v (a v)

private theorem codedDot (G : System V E) (vs : List V) (z : V → Bool × Bool)
    {x : Chain E} (ex : G.Even x) :
    G.dot vs (fun v => code (z v) false) x = G.siteSum vs z x := by
  apply sumEq
  intro v _
  exact (show ∀ b c p q r s : Bool, even4 p q r s = false →
    even4 (code (b,c) false 0 && p) (code (b,c) false 1 && q)
      (code (b,c) false 2 && r) (code (b,c) false 3 && s) =
      wedge (b,c) (coords p q r) by decide) _ _ _ _ _ _ (ex v)

private theorem adjust (G : System V E) (vs : List V) (z : V → Bool × Bool)
    (p : V → Bool) (x : Chain E) :
    G.dot vs (fun v => code (z v) (p v)) x =
      (G.dot vs (fun v => code (z v) false) x ^^ BitSum (fun v => p v && G.entry v x) vs) := by
  unfold dot
  rw [← sumXor]
  apply sumEq
  intro v _
  exact (show ∀ b c a i j k l : Bool,
    even4 (code (b,c) a 0 && i) (code (b,c) a 1 && j)
      (code (b,c) a 2 && k) (code (b,c) a 3 && l) =
    (even4 (code (b,c) false 0 && i) (code (b,c) false 1 && j)
      (code (b,c) false 2 && k) (code (b,c) false 3 && l) ^^
      (a && even4 i j k l)) by decide) _ _ _ _ _ _ _

private theorem glue {vs : List V} (l : Listing vs) (g : G.Graph)
    (a : V → Fin 4 → Bool) (ok : ∀ x, G.dot vs a x = false) :
    ∃ x : Chain E, ∀ v i, x (G.slot v i) = a v i := by
  have perEdge (e : E) : ∃ b : Bool, ∀ v i, G.slot v i = e → b = a v i := by
    obtain ⟨v,i,he⟩ := g.covers e
    subst e
    obtain ⟨w,j,ne,ej,eq⟩ := edgeDot l g a v i
    rw [ok] at eq
    have agree : a v i = a w j :=
      (show ∀ b c : Bool, false = (b ^^ c) → b = c by decide) _ _ eq
    obtain ⟨q,_,ends⟩ := g.other v i
    have same : w = q := ((ends w).mp ⟨j,ej⟩).resolve_left ne
    subst q
    refine ⟨a v i,?_⟩
    intro u k hk
    rcases (ends u).mp ⟨k,hk⟩ with rfl|rfl
    · exact congrArg (a _) (g.injective _ _ _ hk.symm)
    · exact agree.trans (congrArg (a _) (g.injective _ _ _ (ej.trans hk.symm)))
  exact ⟨fun e => (perEdge e).choose, fun v i => (perEdge _).choose_spec v i rfl⟩

/-- The local coordinate image equals its alternating orthogonal
complement. This direction constructs an edge vector by solving the
linear relations and then reconciling both ends of every edge. -/
theorem liftOrthogonal {vs : List V} (l : Listing vs) (g : G.Graph)
    {z : V → Bool × Bool} (orth : ∀ y, G.Even y → G.siteSum vs z y = false) :
    ∃ x, G.Even x ∧ G.atSite x = z := by
  let a := fun v => code (z v) false
  obtain ⟨p,repr⟩ := annihilator (fun _ => True) (fun _ _ _ _ => trivial) vs l.once
      G.entry (entryAdd G) (G.dot vs a) (dotAdd G vs a) (by
        intro y _ hy
        have ey : G.Even y := fun v => hy v (l.all v)
        exact (codedDot G vs z ey).trans (orth y ey))
  obtain ⟨x,slots⟩ := glue l g (fun v => code (z v) (p v)) (by
    intro y
    rw [adjust,← repr y trivial]
    exact Bool.xor_self _)
  refine ⟨x,?_,?_⟩
  · intro v
    rw [slots,slots,slots,slots]
    exact (show ∀ a b c : Bool, even4 (code (a,b) c 0) (code (a,b) c 1)
      (code (a,b) c 2) (code (a,b) c 3) = false by decide) _ _ _
  · funext v
    simp only [atSite,slots]
    exact (show ∀ a b c : Bool, coords (code (a,b) c 0) (code (a,b) c 1)
      (code (a,b) c 2) = (a,b) by decide) _ _ _

/-- An additive functional is determined by its values on single edges. -/
private theorem unitSpan {h : Chain E → Bool} (linear : AdditiveOn (fun _ => True) h)
    (vanish : ∀ e, h (unitAt e) = false) (es : List E) (x : Chain E)
    (cover : ∀ e, x e = true → e ∈ es) : h x = false := by
  induction es generalizing x with
  | nil =>
    have x0 : x = zero := funext (fun e =>
      Bool.eq_false_iff.mpr (fun he => List.not_mem_nil (cover e he)))
    have h0 := linear zero zero trivial trivial
    have zeroAdd : (plus zero zero : Chain E) = zero := rfl
    rw [zeroAdd,Bool.xor_self] at h0
    exact (congrArg h x0).trans h0
  | cons e es ih =>
    have skip (f : E) (ne : f ≠ e) (hf : x f = true) : f ∈ es :=
      (List.mem_cons.mp (cover f hf)).resolve_left ne
    cases bit : x e with
    | false =>
      apply ih
      intro f hf
      exact skip f (fun eq => Bool.false_ne_true (bit.symm.trans ((congrArg x eq).symm.trans hf))) hf
    | true =>
      have rest := ih (plus x (unitAt e)) (by
        intro f hf
        by_cases ne : f = e
        · subst f; simp [plus,unitAt,bit] at hf
        · exact skip f ne (by simpa [plus, unitAt, ne] using hf))
      rw [linear _ _ trivial trivial,vanish e,Bool.xor_false] at rest
      exact rest

/-- The alternating products of two even edge vectors sum to zero. -/
theorem orthogonal {vs : List V} (l : Listing vs) (g : G.Graph)
    {x y : Chain E} (ex : G.Even x) (ey : G.Even y) :
    G.siteSum vs (G.atSite x) y = false := by
  let a := fun v i => x (G.slot v i)
  have trivialDot : G.dot vs a y = false := by
    apply unitSpan (dotAdd G vs a) _ G.edges _ (fun e _ => G.covers e)
    intro e
    obtain ⟨v,i,he⟩ := g.covers e
    subst e
    obtain ⟨w,j,_,ej,eq⟩ := edgeDot l g a v i
    rw [eq]
    simp only [a,ej,Bool.xor_self]
  refine Eq.trans ?_ trivialDot
  apply sumEq
  intro v _
  exact (show ∀ a b c d i j k l : Bool, even4 a b c d = false → even4 i j k l = false →
      wedge (coords a b c) (coords i j k) = even4 (a && i) (b && j) (c && k) (d && l)
      by decide) _ _ _ _ _ _ _ _ (ex v) (ey v)

private theorem splitSum (vs : List V) (p d : V → Bool) :
    (BitSum (fun v => p v && d v) vs ^^ BitSum (fun v => !p v && d v) vs) =
    BitSum d vs := by
  rw [← sumXor]
  apply sumEq
  intro v _
  exact (show ∀ a b : Bool, ((a && b) ^^ (!a && b)) = b by decide) _ _

theorem spansGiveLayers {vs : List V} (l : Listing vs) (g : G.Graph)
    {h : Chain E → Bool} (r : G.TwoSpans vs h) : G.TwoLayers h := by
  obtain ⟨p,z,rep⟩ := r
  have orth (y) (ey : G.Even y) : G.siteSum vs z y = false := by
    unfold siteSum
    rw [← splitSum vs p,← (rep y ey).1,← (rep y ey).2,Bool.xor_self]
  obtain ⟨x, ex, eq⟩ := liftOrthogonal l g orth
  subst z
  refine ⟨x,ex,?_,?_⟩
  · intro y ey inside
    rw [(rep y ey).1]
    refine Eq.trans ?_ (sumConst vs)
    apply sumEq
    intro v _
    have zero := (show ∀ a b c d i j k l : Bool,
        even4 a b c d = false → even4 i j k l = false →
        (i = true → a = true) → (j = true → b = true) →
        (k = true → c = true) → (l = true → d = true) →
        wedge (coords a b c) (coords i j k) = false by decide)
        _ _ _ _ _ _ _ _ (ex v) (ey v) (inside _) (inside _) (inside _) (inside _)
    simp only [atSite,zero,Bool.and_false]
  · intro y ey inside
    rw [(rep y ey).1]
    refine Eq.trans ?_ (sumConst vs)
    apply sumEq
    intro v _
    have zero := (show ∀ a b c d i j k l : Bool,
        even4 a b c d = false → even4 i j k l = false →
        (i = true → !a = true) → (j = true → !b = true) →
        (k = true → !c = true) → (l = true → !d = true) →
        wedge (coords a b c) (coords i j k) = false by decide)
        _ _ _ _ _ _ _ _ (ex v) (ey v) (inside _) (inside _) (inside _) (inside _)
    simp only [atSite,zero,Bool.and_false]

theorem layersGiveSpans {vs : List V} (l : Listing vs) (g : G.Graph)
    {h : Chain E → Bool} (lin : AdditiveOn G.Even h)
    (layers : G.TwoLayers h) : G.TwoSpans vs h := by
  obtain ⟨x,ex,left,right⟩ := layers
  let d := fun v (y : Chain E) => wedge (G.atSite x v) (G.atSite y v)
  have add (v : V) : AdditiveOn G.Even (d v) := by
    intro y z _ _
    exact (show ∀ a b i j k p q r : Bool,
        wedge (a,b) (coords (i ^^ p) (j ^^ q) (k ^^ r)) =
          (wedge (a,b) (coords i j k) ^^ wedge (a,b) (coords p q r))
        by decide) _ _ _ _ _ _ _ _
  have vanish (y) (ey : G.Even y) (ker : ∀ v ∈ vs, d v y = false) : h y = false := by
    let a := fun e => x e && y e
    let b := plus y a
    have ea : G.Even a := by
      intro v
      exact (show ∀ a b c d i j k l : Bool,
          even4 a b c d = false → even4 i j k l = false →
          wedge (coords a b c) (coords i j k) = false →
          even4 (a && i) (b && j) (c && k) (d && l) = false by decide)
          _ _ _ _ _ _ _ _ (ex v) (ey v) (ker v (l.all v))
    have eb := G.plusEven ey ea
    have la := left a ea (fun _ h => (Bool.and_eq_true_iff.mp h).1)
    have rb := right b eb (fun e =>
      (show ∀ x y : Bool, (y ^^ (x && y)) = true → !x = true by decide) (x e) (y e))
    have union : plus a b = y := funext fun e =>
      (show ∀ a b : Bool, (a ^^ (b ^^ a)) = b by decide) (a e) (y e)
    exact (congrArg h union.symm).trans ((lin a b ea eb).trans (congr (congrArg Bool.xor la) rb))
  obtain ⟨c,rep⟩ := annihilator G.Even (fun _ _ => G.plusEven) vs l.once d add h lin vanish
  refine ⟨c,G.atSite x,fun y ey => ⟨rep y ey, ?_⟩⟩
  have both := splitSum vs c (fun v => wedge (G.atSite x v) (G.atSite y v))
  have eq := both.trans (orthogonal l g ex ey)
  exact (rep y ey).trans ((show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ eq)

/-- Two disjoint representations of a linear signing characterize
existence of two Eulerian layers on which every cycle is balanced. -/
theorem twoLayerCriterion {vs : List V} (l : Listing vs) (g : G.Graph)
    {h : Chain E → Bool} (lin : AdditiveOn G.Even h) :
    G.TwoLayers h ↔ G.TwoSpans vs h :=
  ⟨layersGiveSpans l g lin, spansGiveLayers l g⟩

/-- The disjoint spans alone certify a partition of all edges
into simple balanced cycles. -/
theorem disjointDecomposition {vs : List V} (l : Listing vs) (g : G.Graph)
    {h : Chain E → Bool} (r : G.TwoSpans vs h) :
    G.CyclePartition h total := by
  obtain ⟨x,ex,left,right⟩ := spansGiveLayers l g r
  have disj : apart x (neg x) := fun _ e => congrArg Bool.not e
  have union : plus x (neg x) = total := funext fun e =>
    (show ∀ a : Bool, (a ^^ !a) = true by decide) (x e)
  exact union ▸ simplePartition g
    (.join disj (partitionOf ex left) (partitionOf (complementEven ex) right))

end System
end
end Quartic
