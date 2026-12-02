import Std

namespace CubicCompletion

abbrev Port (V : Type) := V × Fin 3

/-- An occupied port and its mate are the two incidences of one edge. -/
structure Graph (V : Type) where
  mate : Port V → Option (Port V)
  reciprocal : ∀ a b, mate a = some b → mate b = some a
  loopless : ∀ a b, mate a = some b → a.1 ≠ b.1

def FiniteLabels (V : Type) := ∃ l : List V, ∀ x, x ∈ l

def Cubic (g : Graph V) := ∀ a, ∃ b, g.mate a = some b

def Step (g : Graph V) (v w : V) (i : Fin 3) :=
  ∃ j, g.mate (v,i) = some (w,j)

structure Star (g : Graph V) (c : Port V → Fin 6) : Prop where
  edge : ∀ a b, g.mate a = some b → c a = c b
  proper : ∀ v i j b d, i ≠ j → g.mate (v,i) = some b →
    g.mate (v,j) = some d → c (v,i) ≠ c (v,j)
  window : ∀ u v w x y i j k l, [u,v,w,x].Nodup → (y = u ∨ y ∉ [u,v,w,x]) →
    Step g u v i → Step g v w j → Step g w x k → Step g x y l →
    c (u,i) ≠ c (w,k) ∨ c (v,j) ≠ c (x,l)

def liftPort (s : Bool) (a : Port V) : Port (V × Bool) := ((a.1,s),a.2)

def doubleMate (g : Graph V) (a : Port (V × Bool)) : Option (Port (V × Bool)) :=
  match g.mate (a.1.1,a.2) with
  | some b => some (liftPort a.1.2 b)
  | none => some (liftPort (!a.1.2) (a.1.1,a.2))

def double (g : Graph V) : Graph (V × Bool) where
  mate := doubleMate g
  reciprocal := by
    rintro ⟨⟨u,s⟩,i⟩ b h
    cases hm : g.mate (u,i) with
    | none =>
      simp [doubleMate,hm,liftPort] at h
      subst b
      simp [doubleMate,hm,liftPort]
    | some t =>
      obtain ⟨v,j⟩ := t
      simp [doubleMate,hm,liftPort] at h
      subst b
      simp [doubleMate,g.reciprocal _ _ hm,liftPort]
  loopless := by
    rintro ⟨⟨u,s⟩,i⟩ b h
    cases hm : g.mate (u,i) with
    | none =>
      simp [doubleMate,hm,liftPort] at h
      subst b
      intro eq
      have contra : s = !s := congrArg (fun z : V × Bool => z.2) eq
      cases s <;> contradiction
    | some t =>
      obtain ⟨v,j⟩ := t
      simp [doubleMate,hm,liftPort] at h
      subst b
      intro eq
      have huv : u = v := congrArg (fun z : V × Bool => z.1) eq
      exact (g.loopless _ _ hm) huv

theorem doubleCubic (g : Graph V) : Cubic (double g) := by
  rintro ⟨⟨u,s⟩,i⟩
  cases hm : g.mate (u,i) <;> simp [double,doubleMate,hm]

theorem doubleFinite (h : FiniteLabels V) : FiniteLabels (V × Bool) := by
  obtain ⟨vs, hv⟩ := h
  refine ⟨vs.map (fun v => (v,false)) ++ vs.map (fun v => (v,true)), ?_⟩
  rintro ⟨v,s⟩
  cases s <;> simp [hv]

theorem liftMate (g : Graph V) (h : g.mate a = some b) :
    (double g).mate (liftPort false a) = some (liftPort false b) := by
  obtain ⟨u,i⟩ := a
  simp [double,doubleMate,liftPort,h]

def left (v : V) := (v,false)

theorem liftStep (g : Graph V) (h : Step g v w i) :
    Step (double g) (left v) (left w) i := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,liftMate g hj⟩

theorem restrictStar (g : Graph V) (h : Star (double g) c) :
    Star g (fun a => c (liftPort false a)) where
  edge := by
    intro a b hab
    exact h.edge _ _ (liftMate g hab)
  proper := by
    intro v i j b d hij hb hd
    exact h.proper (left v) i j _ _ hij (liftMate g hb) (liftMate g hd)
  window := by
    intro u v w x y i j k l hu hy h1 h2 h3 h4
    apply h.window (left u) (left v) (left w) (left x) (left y) i j k l
    · simpa [left] using hu
    · simpa [left] using hy
    · exact liftStep g h1
    · exact liftStep g h2
    · exact liftStep g h3
    · exact liftStep g h4

def Universal := ∀ (V : Type) (_ : FiniteLabels V) (g : Graph V), ∃ c, Star g c
def CubicOnly := ∀ (V : Type) (_ : FiniteLabels V) (g : Graph V), Cubic g → ∃ c, Star g c

theorem equivalence : Universal ↔ CubicOnly := by
  constructor
  · intro h V hv g _
    exact h V hv g
  · intro h V hv g
    obtain ⟨c,hc⟩ := h _ (doubleFinite hv) (double g) (doubleCubic g)
    exact ⟨_,restrictStar g hc⟩

#print axioms equivalence
end CubicCompletion
