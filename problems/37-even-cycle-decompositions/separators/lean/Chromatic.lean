import Gradients

/-! The ordinary number of proper four-colourings and the cut-pair count. -/

namespace Quartic.Counting
open _root_.Quartic.System
open Classical
noncomputable section
variable {V E : Type} {G : System V E}

abbrev Palette (V : Type) := Chain V × Chain V

def rgba (t : Palette V) (v : V) := (t.1 v, t.2 v)

def ProperFour (G : System V E) (t : Palette V) : Prop :=
  ∀ e v w, G.Meets v e → G.Meets w e → w ≠ v → rgba t v ≠ rgba t w

def chiFour (G : System V E) (T : List (Palette V)) : Int :=
  Z T (fun t => ind (ProperFour G t))

def project (l : Listing G.edges) (vs : List V) (t : Palette V) : Label G :=
  ⟨gradient G vs t.1,gradient G vs t.2,gradCut l vs t.1,gradCut l vs t.2⟩

private theorem pairExists (g : G.Graph) (e : E) :
    ∃ v w, w ≠ v ∧ ∀ u, G.Meets u e ↔ u = v ∨ u = w := by
  obtain ⟨v,i,h⟩ := g.covers e
  obtain ⟨w,n,r⟩ := g.other v i
  rw [h] at r
  exact ⟨v,w,n,r⟩

private theorem atEnds (g : G.Graph) {vs : List V} (k : Listing vs)
    (l : Listing G.edges) (t : Palette V) {v w : V} {e : E}
    (ne : w ≠ v) (r : ∀ u, G.Meets u e ↔ u = v ∨ u = w) :
    ((project l vs t).a e = true ∨ (project l vs t).b e = true) ↔ rgba t v ≠ rgba t w := by
  unfold project rgba
  simp only [onEdge g k ne r]
  exact (show ∀ a b c d : Bool, ((a ^^ b) = true ∨ (c ^^ d) = true) ↔ (a,c) ≠ (b,d)
    by decide) (t.1 v) (t.1 w) (t.2 v) (t.2 w)

theorem properProject (g : G.Graph) {vs : List V} (k : Listing vs) (l : Listing G.edges)
    (t : Palette V) : ProperFour G t ↔ proper (project l vs t) := by
  constructor
  · intro h e
    obtain ⟨v,w,n,r⟩ := pairExists g e
    exact (atEnds g k l t n r).mpr (h e v w ((r v).mpr (.inl rfl)) ((r w).mpr (.inr rfl)) n)
  · intro h e a b ha hb n
    obtain ⟨v,w,nw,r⟩ := pairExists g e
    have z := (atEnds g k l t nw r).mp (h e)
    rcases (r a).mp ha with rfl|rfl <;> rcases (r b).mp hb with rfl|rfl
    · exact False.elim (n rfl)
    · exact z
    · exact Ne.symm z
    · exact False.elim (n rfl)

def shift (t u : Palette V) : Palette V := (plus t.1 u.1,plus t.2 u.2)

theorem undoShift (t u : Palette V) : shift t (shift t u) = u :=
  Prod.ext (invert _ _) (invert _ _)

theorem ontoLabels {vs : List V} (k : Listing vs) (l : Listing G.edges) (x : Label G) :
    ∃ t, project l vs t = x := by
  obtain ⟨s,a⟩ := realizeCut k l x.l
  obtain ⟨t,b⟩ := realizeCut k l x.r
  exact ⟨(s,t),same (congrFun a) (congrFun b)⟩

private theorem projectShift (l : Listing G.edges) (vs : List V) (t u : Palette V) :
    project l vs (shift t u) = merge (project l vs t) (project l vs u) :=
  same (congrFun (gradAdd G vs t.1 u.1)) (congrFun (gradAdd G vs t.2 u.2))

private theorem mergeZero (x y : Label G) : merge x y = x ↔ y = blank G := by
  constructor
  · intro h
    have z : ∀ a b : Bool, (a ^^ b) = a → b = false := by decide
    exact same (fun i => z _ _ (congrArg (fun t => t.a i) h))
               (fun i => z _ _ (congrArg (fun t => t.b i) h))
  · rintro rfl
    apply same <;> intro i <;> simp [blank,merge,plus,zero]

def fiber (l : Listing G.edges) (vs : List V) (T : List (Palette V)) (x : Label G) : Int :=
  Z T (fun t => ind (project l vs t = x))

theorem uniform {vs : List V} (k : Listing vs) (l : Listing G.edges)
    {T : List (Palette V)} (p : Listing T) (x : Label G) :
    fiber l vs T x = fiber l vs T (blank G) := by
  obtain ⟨t,rfl⟩ := ontoLabels k l x
  unfold fiber
  rw [← zchange p (shift t) (shift t) (undoShift t) (undoShift t)
    (fun u => ind (project l vs u = project l vs t))]
  exact zeq _ (fun u => by rw [projectShift,mergeZero])

theorem countFour (g : G.Graph) {vs : List V} (k : Listing vs) (l : Listing G.edges)
    {T : List (Palette V)} (p : Listing T) {L : List (Label G)} (r : Listing L) :
    chiFour G T = fiber l vs T (blank G) * properCount L := by
  calc
    _ = Z T (fun t => Z L (fun x => ind (x = project l vs t) * ind (proper x))) := by
      apply zeq
      intro t
      rw [zAt r, properProject g k l]
    _ = Z L (fun x => fiber l vs T x * ind (proper x)) := by
      rw [zswap T L (fun t x => ind (x = project l vs t) * ind (proper x))]
      apply zeq
      intro x
      rw [zright]
      have a : ∀ t, ind (x = project l vs t) = ind (project l vs t = x) := by
        intro t
        rw [eq_comm (a := x)]
      rw [zeq T a]
      rfl
    _ = _ := by
      simp only [uniform k l p]
      exact zmul _ _ _

/-- The nondivisibility test for the ordinary four-colouring count.
Neither connectedness nor a bound on the order is used. -/
theorem chromatic (g : G.Graph) {vs : List V} (k : Listing vs) (l : Listing G.edges)
    (e : E) (even : BitSum total G.edges = false) {ms : List (Chain E)} (a : Listing ms)
    {T : List (Palette V)} (p : Listing T) {L : List (Label G)} (r : Listing L)
    (h : ¬ 9 ∣ chiFour G T) :
    G.CyclePartition (fun s => BitSum s G.edges) total := by
  apply nine g l e even a r
  intro bad
  apply h
  rw [countFour g k l p r]
  obtain ⟨x,eq⟩ := bad
  rw [eq]
  exact ⟨fiber l vs T (blank G) * x,by grind⟩

end
end Quartic.Counting
