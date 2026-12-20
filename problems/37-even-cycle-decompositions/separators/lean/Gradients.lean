import Complement

/-! Identifying the annihilator of even edge sets with vertex differences. -/
namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E : Type} {G : System V E}

def incidence (G : System V E) (v : V) (z : Chain E) : Bool :=
  even4 (z (G.slot v 0)) (z (G.slot v 1)) (z (G.slot v 2)) (z (G.slot v 3))

def pairSum (G : System V E) (vs : List V) (t : Chain V) (z : Chain E) : Bool :=
  BitSum (fun v => t v && incidence G v z) vs

def gradient (G : System V E) (vs : List V) (t : Chain V) : Chain E :=
  fun e => pairSum G vs t (unitAt e)

private theorem xorSum (vs : List V) (x y : Chain V) :
    BitSum (plus x y) vs = (BitSum x vs ^^ BitSum y vs) := addSum vs x y

private theorem nullSum (vs : List V) :
    BitSum (zero : Chain V) vs = false := by
  induction vs with
  | nil => rfl
  | cons v t ih => rw [BitSum,ih]; rfl

private theorem unitSum {vs : List V} (l : Listing vs) (v : V) (b : Bool) :
    BitSum (fun i => if i = v then b else false) vs = b := by
  cases b with
  | false =>
    have e : (fun i => if i = v then false else false) = (zero : Chain V) := by
      funext i
      by_cases h : i = v <;> simp [h,zero]
    rw [e]
    exact nullSum vs
  | true =>
    have e : (fun i => if i = v then true else false) = unitAt v := by
      funext i
      by_cases h : i = v <;> simp [h,unitAt]
    rw [e,pop _ _ l.once]
    simp [l.all v]

private theorem readBit {es : List E} (l : Listing es) (e : E) (q : Chain E) :
    prodBit es q (unitAt e) = q e := by
  have h : meet q (unitAt e) = (fun i => if i = e then q e else false) := by
    funext i
    by_cases a : i = e <;> simp [a,meet,unitAt]
  rw [prodBit,h,unitSum l]

private theorem incAdd (G : System V E) (v : V) (x y : Chain E) :
    incidence G v (plus x y) = (incidence G v x ^^ incidence G v y) :=
  (show ∀ a b c d i j k l : Bool,
    even4 (a ^^ i) (b ^^ j) (c ^^ k) (d ^^ l) = (even4 a b c d ^^ even4 i j k l)
      by decide) (x (G.slot v 0)) (x (G.slot v 1)) (x (G.slot v 2)) (x (G.slot v 3))
        (y (G.slot v 0)) (y (G.slot v 1)) (y (G.slot v 2)) (y (G.slot v 3))

private theorem dotAdd (vs : List V) (a x y : Chain V) :
    prodBit vs a (plus x y) = (prodBit vs a x ^^ prodBit vs a y) := by
  have h : meet a (plus x y) = plus (meet a x) (meet a y) := by
    funext i
    exact (show ∀ a x y : Bool, (a && (x ^^ y)) = ((a && x) ^^ (a && y)) by decide)
      (a i) (x i) (y i)
  unfold prodBit
  rw [h,xorSum]

theorem gradAdd (G : System V E) (vs : List V) (s t : Chain V) :
    gradient G vs (plus s t) = plus (gradient G vs s) (gradient G vs t) := by
  funext e
  unfold gradient pairSum
  have h : (fun v => plus s t v && incidence G v (unitAt e)) =
      plus (fun v => s v && incidence G v (unitAt e))
           (fun v => t v && incidence G v (unitAt e)) := by
    funext i
    exact (show ∀ a b c : Bool, ((a ^^ b) && c) = ((a && c) ^^ (b && c)) by decide)
      (s i) (t i) (incidence G i (unitAt e))
  rw [h,xorSum]
  rfl

theorem gradCut (l : Listing G.edges) (vs : List V) (t : Chain V) : Cut G (gradient G vs t) := by
  let h := pairSum G vs t
  have lin : AdditiveOn (fun _ => True) h := by
    intro x y _ _
    have r : (fun v => t v && incidence G v (plus x y)) =
        (fun v => t v && plus (fun i => incidence G i x) (fun i => incidence G i y) v) := by
      funext v
      rw [incAdd]; rfl
    unfold h pairSum
    rw [r]
    exact dotAdd vs t (fun i => incidence G i x) (fun i => incidence G i y)
  have kill (x : Chain E) (ex : G.Even x) : h x = false := by
    have q : (fun v => t v && incidence G v x) = zero := by
      funext v
      have ev : incidence G v x = false := ex v
      simp [ev,zero]
    unfold h pairSum
    rw [q,nullSum]
  have vanish : ∀ x : Chain E, True → (∀ e ∈ G.edges, x e = false) → h x = false := by
    intro x _ hx
    have a : x = zero := funext (fun e => hx e (l.all e))
    subst x
    exact kill _ (fun _ => rfl)
  obtain ⟨q,r⟩ := annihilator (fun _ => True) (fun _ _ _ _ => trivial) G.edges l.once
    (fun i x => x i) (fun _ _ _ _ _ => rfl) h lin vanish
  have eq : gradient G vs t = q := by
    funext e
    exact (r (unitAt e) trivial).trans (readBit l e q)
  rw [eq]
  intro x ex
  exact (r x trivial).symm.trans (kill _ ex)

theorem realizeCut {vs : List V} (k : Listing vs) (l : Listing G.edges)
    {q : Chain E} (c : Cut G q) : ∃ t, gradient G vs t = q := by
  have vanish : ∀ x : Chain E, True → (∀ v ∈ vs, incidence G v x = false) →
      prodBit G.edges q x = false := fun x _ e => c x (fun v => e v (k.all v))
  obtain ⟨t,r⟩ := annihilator (fun _ => True) (fun _ _ _ _ => trivial) vs k.once
    (incidence G) (fun v x y _ _ => incAdd G v x y) (prodBit G.edges q)
    (fun x y _ _ => dotAdd _ _ _ _) vanish
  exact ⟨t, funext (fun e => (r (unitAt e) trivial).symm.trans (readBit l e q))⟩

private theorem unitInc (g : G.Graph) (v : V) (e : E) :
    incidence G v (unitAt e) = decide (G.Meets v e) := by
  by_cases a : G.Meets v e
  · rw [decide_eq_true a]
    obtain ⟨j,h⟩ := a
    have step (i : Fin 4) : unitAt e (G.slot v i) = (if i = j then true else false) := by
      by_cases p : i = j
      · simp [p,h,unitAt]
      · have q : G.slot v i ≠ e := fun he => p (g.injective v _ _ (he.trans h.symm))
        simp [p,q,unitAt]
    have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    simp only [incidence,step,even4]
    rcases four j with rfl|rfl|rfl|rfl <;> simp
  · have h (i : Fin 4) : G.slot v i ≠ e := fun q => a ⟨_,q⟩
    simp [incidence,unitAt,even4,h,a]

theorem onEdge (g : G.Graph) {vs : List V} (k : Listing vs) {v w : V} {e : E}
    (diff : w ≠ v) (ends : ∀ u, G.Meets u e ↔ u = v ∨ u = w) (t : Chain V) :
    gradient G vs t e = (t v ^^ t w) := by
  have h : (fun i => t i && incidence G i (unitAt e)) =
      plus (fun i => if i = v then t v else false)
        (fun i => if i = w then t w else false) := by
    funext i
    rw [unitInc g]
    by_cases a : i = v
    · subst i
      simp [plus,ends,Ne.symm diff]
    · by_cases b : i = w
      · subst i
        simp [plus,ends,diff]
      · simp [plus,ends,a,b]
  unfold gradient pairSum
  rw [h,xorSum,unitSum k,unitSum k]

end
end Quartic.Counting
