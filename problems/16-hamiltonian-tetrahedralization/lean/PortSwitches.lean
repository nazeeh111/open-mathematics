import Lean

/-! At each box the two allowed pairings have the same contribution
to the parity of every cut. Connectedness means that any binary
coloring that is constant across edges is constant everywhere. -/
namespace PortSwitches
variable {V : Type}

structure Box (V : Type) where
  a : V
  b : V
  c : V
  d : V

abbrev Edges (V : Type) := List (V × V)
abbrev Cut (V : Type) := V → Bool

def Box.take (w : Box V) (alt : Bool) (E : Edges V) : Edges V :=
  if alt then (w.a,w.c) :: (w.b,w.d) :: E
  else (w.a,w.b) :: (w.c,w.d) :: E

def Closed (f : Cut V) (E : Edges V) : Prop :=
  ∀ e ∈ E, f e.1 = f e.2

def Tied (f : Cut V) (w : Box V) : Prop :=
  f w.a = f w.b ∧ f w.a = f w.c ∧ f w.a = f w.d

def Constant (f : Cut V) : Prop := ∀ x y, f x = f y

def Linked (E : Edges V) (W : List (Box V)) : Prop :=
  ∀ f : Cut V, Closed f E → (∀ w ∈ W, Tied f w) → Constant f

def parity (f : Cut V) : Edges V → Bool
  | [] => false
  | (x,y)::E => (f x ^^ f y) ^^ parity f E

def zeros : List (Box V) → Edges V → Edges V
  | [], E => E
  | w::W, E => zeros W (w.take false E)

def EvenCuts (E : Edges V) (W : List (Box V)) : Prop :=
  ∀ f : Cut V, parity f (zeros W E) = false

inductive Resolution : List (Box V) → Edges V → Edges V → Prop
  | ready {E} : Resolution [] E E
  | step {W E F} (w : Box V) (alt : Bool) :
      Resolution W (w.take alt E) F → Resolution (w :: W) E F

theorem parity_closed (f : Cut V) (E : Edges V) (h : Closed f E) :
    parity f E = false := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rcases e with ⟨x,y⟩
    have eq : f x = f y := h (x,y) (by simp)
    have hh : Closed f E := fun e he => h e (by simp [he])
    simp [parity, eq, ih hh]

private theorem swap_parity (a b c d p : Bool) :
    ((a ^^ c) ^^ ((b ^^ d) ^^ p)) = ((a ^^ b) ^^ ((c ^^ d) ^^ p)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> rfl

theorem take_parity (w : Box V) (alt : Bool) (f : Cut V) (E : Edges V) :
    parity f (w.take alt E) = parity f (w.take false E) := by
  cases alt
  · rfl
  · exact swap_parity _ _ _ _ _

private theorem more (f : Cut V) (W : List (Box V)) (E F : Edges V)
    (eq : parity f E = parity f F) :
    parity f (zeros W E) = parity f (zeros W F) := by
  induction W generalizing E F with
  | nil => exact eq
  | cons w W ih =>
    apply ih (w.take false E) (w.take false F)
    simp [Box.take, parity, eq]

theorem keep_even {w : Box V} {W : List (Box V)} {E : Edges V}
    (he : EvenCuts E (w::W)) (alt : Bool) : EvenCuts (w.take alt E) W := by
  intro f
  exact (more f W _ _ (take_parity w alt f E)).trans (he f)

private theorem quiet (f : Cut V) (W : List (Box V)) (E : Edges V)
    (h : ∀ w ∈ W, Tied f w) : parity f (zeros W E) = parity f E := by
  induction W generalizing E with
  | nil => rfl
  | cons w W ih =>
    have hw := h w (by simp)
    rw [zeros, ih (w.take false E) (fun t ht => h t (by simp [ht]))]
    have ed := hw.2.1.symm.trans hw.2.2
    simp [Box.take, parity, hw.1, ed]

private theorem loss {w : Box V} {W : List (Box V)} {E : Edges V}
    (hl : Linked E (w::W)) (alt : Bool) (bad : ¬ Linked (w.take alt E) W) :
    ∃ f : Cut V, Closed f E ∧ (∀ t ∈ W, Tied f t) ∧
       Closed f (w.take alt []) ∧ ¬ Tied f w := by
  rw [Linked] at bad
  obtain ⟨f, bad⟩ := Classical.not_forall.mp bad
  have h := Classical.not_imp.mp bad
  have k := Classical.not_imp.mp h.2
  have fe : Closed f E := by
    intro e he
    apply h.1 e
    cases alt <;> simp [Box.take, he]
  refine ⟨f,fe,k.1,?_,?_⟩
  · intro e he
    apply h.1 e
    cases alt <;> simp [Box.take] at he ⊢ <;> rcases he with a|a <;> simp [a]
  · exact fun hw => k.2 (hl f fe (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hw
      exact k.1 _ ht))

theorem choose {w : Box V} {W : List (Box V)} {E : Edges V}
    (hl : Linked E (w::W)) (he : EvenCuts E (w::W)) :
    ∃ a : Bool, Linked (w.take a E) W := by
  by_cases l : Linked (w.take false E) W
  · exact ⟨false,l⟩
  by_cases r : Linked (w.take true E) W
  · exact ⟨true,r⟩
  obtain ⟨f,fe,ft,fp,fn⟩ := loss hl false l
  obtain ⟨g,ge,gt,gp,gn⟩ := loss hl true r
  have fab : f w.a = f w.b := fp (w.a,w.b) (by simp [Box.take])
  have fcd : f w.c = f w.d := fp (w.c,w.d) (by simp [Box.take])
  have gac : g w.a = g w.c := gp (w.a,w.c) (by simp [Box.take])
  have gbd : g w.b = g w.d := gp (w.b,w.d) (by simp [Box.take])
  have fac : f w.a ≠ f w.c := fun e => fn ⟨fab,e,e.trans fcd⟩
  have gab : g w.a ≠ g w.b := fun e => gn ⟨e,gac,e.trans gbd⟩
  let z : Cut V := fun v => decide (f w.a = f v ∧ g w.a = g v)
  have ze : Closed z E := by
    intro e h
    simp only [z,fe e h,ge e h]
  have zt : ∀ t ∈ W, Tied z t := by
    intro t ht
    obtain ⟨a,b,c⟩ := ft t ht
    obtain ⟨i,j,k⟩ := gt t ht
    unfold Tied
    simp [z,← a,← b,← c,← i,← j,← k]
  have odd : parity z (w.take false E) = false := by
    rw [← quiet z W _ zt]
    exact he z
  have zd : f w.a ≠ f w.d := fun e => fac (e.trans fcd.symm)
  rw [show w.take false E = (w.a,w.b)::(w.c,w.d)::E from rfl,
      parity, parity, parity_closed z E ze] at odd
  simp [z, fac, gab, zd] at odd

theorem connected_choice (W : List (Box V)) (E : Edges V)
    (hl : Linked E W) (he : EvenCuts E W) :
    ∃ F : Edges V, Resolution W E F ∧ Linked F [] := by
  induction W generalizing E with
  | nil => exact ⟨E,.ready,hl⟩
  | cons w W ih =>
    obtain ⟨a,ha⟩ := choose hl he
    obtain ⟨F,hF,k⟩ := ih _ ha (keep_even he a)
    exact ⟨F,.step w a hF,k⟩

theorem necessary {W : List (Box V)} {E F : Edges V}
    (res : Resolution W E F) (hc : Linked F []) : Linked E W := by
  induction res with
  | ready => exact hc
  | @step W E F w a _ ih =>
    intro f fe ft
    have w0 := ft w (by simp)
    have hh : Closed f (w.take a E) := by
      intro e he
      cases a <;> simp only [Box.take, Bool.false_eq_true,
        if_false, if_true, List.mem_cons] at he
      · rcases he with rfl|rfl|h
        · exact w0.1
        · exact w0.2.1.symm.trans w0.2.2
        · exact fe e h
      · rcases he with rfl|rfl|h
        · exact w0.2.1
        · exact w0.1.symm.trans w0.2.2
        · exact fe e h
    exact ih hc f hh (fun t ht => ft t (by simp [ht]))

#print axioms parity_closed
#print axioms take_parity
#print axioms keep_even
#print axioms choose
#print axioms connected_choice
#print axioms necessary
end PortSwitches
