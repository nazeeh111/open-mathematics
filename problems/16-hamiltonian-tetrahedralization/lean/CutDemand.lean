import PeelParity

namespace CutDemand
open PeelParity

variable {V E : Type}

/-- No cut with both shores nonempty misses the selected edges. -/
def Connected (G : Map V E) (f : E → Bool) : Prop :=
  ∀ (χ : V → Bool) (a b : V), χ a ≠ χ b → Present G f χ

def Joins (G : Map V E) (a b : V) : Prop :=
  ∃ f, ∀ χ, cut G f χ = (χ a != χ b)

theorem zero (G : Map V E) (χ : V → Bool) :
    cut G (fun _ => false) χ = false := by
  unfold cut
  induction G.edges with
  | nil => rfl
  | cons e es ih => simp [bitSum] at ih ⊢; exact ih

theorem joins_refl (G : Map V E) (a : V) : Joins G a a :=
  ⟨fun _ => false, fun χ => by simp [zero]⟩

theorem joins_symm (G : Map V E) {a b : V} (h : Joins G a b) : Joins G b a := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun χ => ?_⟩
  rw [hf]
  cases χ a <;> cases χ b <;> rfl

theorem joins_trans (G : Map V E) {a b c : V}
    (h : Joins G a b) (k : Joins G b c) : Joins G a c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨add f g, fun χ => ?_⟩
  rw [cut_add, hf, hg]
  cases χ a <;> cases χ b <;> cases χ c <;> rfl

private theorem one_bit [DecidableEq E] (e : E) (h : E → Bool)
    (L : List E) (nd : L.Nodup) :
    bitSum (fun i => decide (i = e) && h i) L =
      (decide (e ∈ L) && h e) := by
  induction L with
  | nil => simp [bitSum]
  | cons i rest ih =>
    obtain ⟨notin, sub⟩ := List.nodup_cons.mp nd
    simp only [bitSum, ih sub]
    by_cases eq : i = e
    · subst i
      simp [notin]
    · simp [eq, Ne.symm eq]

theorem joins_edge (G : Map V E) (nd : G.edges.Nodup) (e : E) (he : e ∈ G.edges) :
    Joins G (G.ends e).1 (G.ends e).2 := by
  classical
  refine ⟨fun i => decide (i = e), fun χ => ?_⟩
  unfold cut
  rw [one_bit e (cross G χ) G.edges nd]
  simp [he, cross]

theorem joins_all (G : Map V E) (nd : G.edges.Nodup)
    (conn : Connected G (fun _ => true)) (a b : V) : Joins G a b := by
  classical
  let side := fun v => decide (Joins G a v)
  apply Classical.byContradiction
  intro miss
  have diff : side a ≠ side b := by simp [side, joins_refl G a, miss]
  obtain ⟨e, he, hc, _⟩ := conn side a b diff
  have step := joins_edge G nd e he
  have equivalent : Joins G a (G.ends e).1 ↔ Joins G a (G.ends e).2 :=
    ⟨fun j => joins_trans G j step, fun j => joins_trans G j (joins_symm G step)⟩
  simp [cross, side, equivalent] at hc

/-- Adding an unordered pair of demands adds one to the degree of each
    endpoint modulo two. Repeated endpoints cancel. -/
def demand (pairs : List (V × V)) (χ : V → Bool) : Bool :=
  bitSum (fun uv => χ uv.1 != χ uv.2) pairs

theorem prescribed (G : Map V E) (nd : G.edges.Nodup)
    (conn : Connected G (fun _ => true)) (pairs : List (V × V)) :
    ∃ f, ∀ χ, cut G f χ = demand pairs χ := by
  induction pairs with
  | nil => exact ⟨_, zero G⟩
  | cons uv tail ih =>
    obtain ⟨a, ha⟩ := joins_all G nd conn uv.1 uv.2
    obtain ⟨b, hb⟩ := ih
    refine ⟨add a b, fun χ => ?_⟩
    rw [cut_add, ha, hb]
    rfl

theorem collapsible (G : Map V E) (nd : G.edges.Nodup)
    (conn : Connected G (fun _ => true))
    (order : Covers G (fun _ => true)) (pairs : List (V × V)) :
    ∃ f, Connected G f ∧ ∀ χ, cut G f χ = demand pairs χ := by
  obtain ⟨a, ha⟩ := prescribed G nd conn pairs
  obtain ⟨g, span, same⟩ := connected_representative G order a
  exact ⟨g, fun χ v w h => span χ (conn χ v w h),
         fun χ => (same χ).trans (ha χ)⟩


/-- Inserting an edge, if absent, moves the corresponding odd endpoint
    from its first end to its second. When no insertion is needed it stays
    put. Equal endpoints represent empty odd demand. -/
theorem install (G : Map V E) (nd : G.edges.Nodup) {e : E} (he : e ∈ G.edges)
    {f : E → Bool} {w : V}
    (par : ∀ χ, cut G f χ = (χ (G.ends e).1 != χ w)) :
    ∃ (g : E → Bool) (v : V), g e = true ∧
      (∀ i, f i = true → g i = true) ∧
      (v = (G.ends e).1 ∨ v = (G.ends e).2) ∧
      ∀ χ, cut G g χ = (χ v != χ w) := by
  classical
  cases own : f e with
  | true => exact ⟨f, _, own, fun _ h => h, .inl rfl, par⟩
  | false =>
    let delta := fun i => decide (i = e)
    have bit (χ : V → Bool) : cut G delta χ = cross G χ e := by
      unfold cut delta
      rw [one_bit e (cross G χ) G.edges nd]
      simp [he]
    refine ⟨add f delta, (G.ends e).2, by simp [add, delta, own], ?_, .inr rfl, ?_⟩
    · intro i h
      have hne : i ≠ e := by
        intro eq
        subst i
        rw [own] at h
        contradiction
      simp [add, delta, hne, h]
    · intro χ
      rw [cut_add, par, bit]
      unfold cross
      cases χ (G.ends e).1 <;> cases χ (G.ends e).2 <;> cases χ w <;> rfl

/-- Two omitted labels may coincide. The selected connected graph
    contains both and has at most two odd vertices. The possible endpoints
    belong to the two respective omitted edges. -/
theorem two_edges [DecidableEq E] (G : Map V E) (nd : G.edges.Nodup)
    (conn : Connected G (fun _ => true)) (e d : E)
    (he : e ∈ G.edges) (hd : d ∈ G.edges)
    (order : Covers G (fun i => decide (i ≠ e ∧ i ≠ d))) :
    ∃ (g : E → Bool) (v w : V), Connected G g ∧ g e = true ∧ g d = true ∧
      (v = (G.ends e).1 ∨ v = (G.ends e).2) ∧
      (w = (G.ends d).1 ∨ w = (G.ends d).2) ∧
      ∀ χ, cut G g χ = (χ v != χ w) := by
  obtain ⟨f, par⟩ := joins_all G nd conn (G.ends e).1 (G.ends d).1
  obtain ⟨a, same, meet⟩ := switches G order f
  obtain ⟨b, v, be, ab, loc, bpar⟩ :=
    install G nd he (f := a) (w := (G.ends d).1) (fun χ => (same χ).trans (par χ))
  have rev (χ : V → Bool) : cut G b χ = (χ (G.ends d).1 != χ v) := by
    rw [bpar]
    cases χ v <;> cases χ (G.ends d).1 <;> rfl
  obtain ⟨g, w, gd, bg, pos, gpar⟩ := install G nd hd rev
  refine ⟨g, v, w, ?_, bg _ be, gd, loc, pos, ?_⟩
  · intro χ u x diff
    by_cases ce : cross G χ e = true
    · exact ⟨e, he, ce, bg _ be⟩
    by_cases cd : cross G χ d = true
    · exact ⟨d, hd, cd, gd⟩
    have incl : Included G (fun i => decide (i ≠ e ∧ i ≠ d)) χ := by
      intro i _ hi
      apply decide_eq_true
      exact ⟨fun eq => ce (eq ▸ hi), fun eq => cd (eq ▸ hi)⟩
    obtain ⟨i, hi, hc, ha⟩ := meet χ incl (conn χ u x diff)
    exact ⟨i, hi, hc, bg i (ab i ha)⟩
  · intro χ
    rw [gpar]
    cases χ v <;> cases χ w <;> rfl

#print axioms install
#print axioms two_edges

#print axioms zero
#print axioms joins_refl
#print axioms joins_symm
#print axioms joins_trans
#print axioms joins_edge
#print axioms joins_all
#print axioms prescribed
#print axioms collapsible
end CutDemand
