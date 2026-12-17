import Labels

/-! Signed sums for separate masks and for complementary masks. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E : Type} {G : System V E}

def valid (m : Chain E) (x : Label G) : Prop :=
  Cut G (meet m x.a) ∧ Cut G (meet m x.b)

def proper (x : Label G) : Prop := ∀ i, x.a i = true ∨ x.b i = true

def phase (es : List E) (s : Chain E) : Int := if BitSum s es then -1 else 1

def unitAt (e : E) : Chain E := fun i => decide (i = e)

theorem invert (s m : Chain E) : plus s (plus s m) = m := by
  funext i
  simp [plus]

theorem pop (es : List E) (e : E) (d : es.Nodup) :
    BitSum (unitAt e) es = decide (e ∈ es) := by
  induction es with
  | nil => simp [BitSum]
  | cons x t ih =>
    obtain ⟨ne,l⟩ := List.nodup_cons.mp d
    rw [BitSum,ih l]
    by_cases h : x = e
    · subst e; simp [unitAt,ne]
    · simp [unitAt,h,Ne.symm h]

theorem toggle (es : List E) (s m : Chain E) (p : BitSum s es = true) :
    phase es (plus s m) = -phase es m := by
  unfold phase
  rw [addSum,p]
  cases BitSum m es <;> decide

theorem signSum {es : List E} (l : Listing es) (e : E)
    {ms : List (Chain E)} (p : Listing ms) :
    Z ms (phase es) = 0 := by
  apply cancel p (plus (unitAt e)) (invert _) _
  intro m
  apply toggle
  simp [pop es e l.once,l.all e]

theorem singletonSum {ms : List (Chain E)} (allm : Listing ms)
    (l : Listing G.edges) (x : Label G) :
    Z ms (fun s => phase G.edges s * ind (vanishes s x)) = ind (proper x) := by
  by_cases a : proper x
  · have h (s : Chain E) : vanishes s x ↔ s = zero := by
      constructor
      · intro hs
        funext i
        cases e : s i with
        | false => rfl
        | true =>
          obtain ⟨u,v⟩ := hs i e
          have bad := a i
          simp [u,v] at bad
      · rintro rfl i h
        contradiction
    have z : BitSum (zero : Chain E) G.edges = false := by
      generalize G.edges = t
      induction t with
      | nil => rfl
      | cons i t ih => rw [BitSum,ih]; rfl
    calc
      _ = Z ms (fun s => ind (s = zero) * phase G.edges s) :=
          zeq _ (fun i => by rw [h,Int.mul_comm])
      _ = _ := by rw [zAt allm]; simp [phase,z,ind,a]
  · have miss : ∃ e, x.a e = false ∧ x.b e = false := by
      apply Classical.byContradiction
      intro no
      apply a
      intro e
      cases ha : x.a e <;> cases hb : x.b e <;> simp
      exact no ⟨e,ha,hb⟩
    obtain ⟨e,u,v⟩ := miss
    have keep (m : Chain E) (h : vanishes m x) : vanishes (plus (unitAt e) m) x := by
      intro i hi
      by_cases q : i = e
      · subst i; exact ⟨u,v⟩
      · apply h i
        simpa [unitAt,plus,q] using hi
    have flip (m : Chain E) : vanishes (plus (unitAt e) m) x ↔ vanishes m x :=
      ⟨fun k => by simpa only [invert] using keep _ k,keep _⟩
    have oe : BitSum (unitAt e) G.edges = true := by simp [pop _ _ l.once,l.all e]
    rw [show ind (proper x) = 0 by simp [ind,a]]
    apply cancel allm (plus (unitAt e)) (invert _)
    intro m
    rw [toggle _ _ _ oe,flip,Int.neg_mul]

theorem along (s m : Chain E) (x : Label G) (h : valid s x) (k : valid m x) :
    valid (plus s m) x := by
  have e (a : Chain E) : meet (plus s m) a = plus (meet s a) (meet m a) :=
    funext fun i =>
      (show ∀ r t u : Bool, ((r ^^ t) && u) = ((r && u) ^^ (t && u)) by decide)
        (s i) (m i) (a i)
  unfold valid
  rw [e,e]
  exact ⟨plusCut h.1 k.1,plusCut h.2 k.2⟩

theorem vanishSum (g : G.Graph) (l : Listing G.edges)
    {ms : List (Chain E)} (allm : Listing ms)
    (miss : ¬ G.CyclePartition (fun s => BitSum s G.edges) total) (x : Label G) :
    Z ms (fun s => phase G.edges s * ind (valid s x)) = 0 := by
  have q : ∃ s, valid s x ∧ BitSum s G.edges = true := by
    apply Classical.byContradiction
    intro no
    apply miss
    apply cutPartition g l x.l x.r
    intro s a b
    cases u : BitSum s G.edges with
    | false => rfl
    | true => exact False.elim (no ⟨s,⟨a,b⟩,u⟩)
  obtain ⟨s,k,h⟩ := q
  have flip (m : Chain E) : valid (plus s m) x ↔ valid m x :=
    ⟨fun j => by simpa only [invert] using along _ _ _ k j,along _ _ _ k⟩
  apply cancel allm (plus s) (invert _)
  intro m
  rw [toggle _ _ _ h,flip,Int.neg_mul]

end
end Quartic.Counting
