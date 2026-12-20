import Std

namespace PeelParity

/-- A graph presented by edge labels and endpoints. Parallel edges and loops
    are allowed. A label used more than once would act with multiplicity. -/
structure Map (V E : Type) where
  edges : List E
  ends : E → V × V

variable {V E : Type}

def cross (G : Map V E) (χ : V → Bool) (e : E) :=
  χ (G.ends e).1 != χ (G.ends e).2

def bitSum (f : E → Bool) : List E → Bool
  | [] => false
  | e :: es => f e != bitSum f es

/-- The parity of a cut in a selection of edges. A singleton cut gives
    the degree parity of a vertex. -/
def cut (G : Map V E) (f : E → Bool) (χ : V → Bool) :=
  bitSum (fun e => f e && cross G χ e) G.edges

def Even (G : Map V E) (f : E → Bool) :=
  ∀ χ, cut G f χ = false

def add (f g : E → Bool) (e : E) := f e != g e

theorem cut_add (G : Map V E) (f g : E → Bool) (χ : V → Bool) :
    cut G (add f g) χ = (cut G f χ != cut G g χ) := by
  unfold cut
  induction G.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [bitSum]
    rw [ih]
    simp only [add]
    have law (a b c d k : Bool) :
        (((a != b) && c) != (d != k)) = (((a && c) != d) != ((b && c) != k)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> rfl
    exact law _ _ _ _ _

theorem parity_length (f : E → Bool) (es : List E) :
    bitSum f es = decide ((es.filter f).length % 2 = 1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : f e
    · simp [List.filter, bitSum, ih, h]
    · have flip (n : Nat) :
          (true != decide (n % 2 = 1)) = decide ((n+1) % 2 = 1) := by
        by_cases u : n % 2 = 1
        · have k : (n+1) % 2 = 0 := by omega
          simp [u, k]
        · have k : (n+1) % 2 = 1 := by omega
          simp [u, k]
      simp only [bitSum, h, ih, List.filter_cons_of_pos h, List.length_cons]
      exact flip _

theorem small_choice (es : List E) (f : E → Bool) (bound : es.length ≤ 3) :
    (es.filter (fun e => !f e)).length ≤ 1 ∨ (es.filter f).length ≤ 1 := by
  suffices (es.filter (fun e => !f e)).length + (es.filter f).length = es.length by omega
  clear bound
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : f e <;> simp [List.filter, h] <;> omega

/-- At a layer use an even subgraph containing at most three edges that
    have not appeared in earlier layers. Every edge must eventually appear. -/
inductive Covers (G : Map V E) : (E → Bool) → Prop where
  | done {r} (empty : ∀ e ∈ G.edges, r e = false) : Covers G r
  | step {r} (c : E → Bool) (parity : Even G c)
      (degree : (G.edges.filter (fun e => r e && c e)).length ≤ 3)
      (rest : Covers G (fun e => r e && !c e)) : Covers G r

def Present (G : Map V E) (f : E → Bool) (χ : V → Bool) : Prop :=
  ∃ e ∈ G.edges, cross G χ e = true ∧ f e = true

def Spans (G : Map V E) (f : E → Bool) : Prop :=
  ∀ χ, Present G (fun _ => true) χ → Present G f χ

def Included (G : Map V E) (r : E → Bool) (χ : V → Bool) : Prop :=
  ∀ e ∈ G.edges, cross G χ e = true → r e = true

private theorem filter_bound (es : List E) (f g : E → Bool)
    (h : ∀ e ∈ es, f e = true → g e = true) :
    (es.filter f).length ≤ (es.filter g).length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    specialize ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    specialize h e (by simp)
    cases x : f e <;> cases y : g e <;> simp [x, y] at h
    all_goals simp [List.filter, x, y] <;> omega

theorem witness (G : Map V E) (r c f : E → Bool) (χ : V → Bool)
    (ev : Even G c) (incl : Included G r χ) (someEdge : Present G c χ)
    (few : ((G.edges.filter (fun e => r e && c e)).filter (fun e => !f e)).length ≤ 1) :
    Present G f χ := by
  classical
  apply Classical.byContradiction
  intro no
  let s := fun e => c e && cross G χ e
  have hpos : 0 < (G.edges.filter s).length := by
    apply List.length_pos_iff.mpr
    obtain ⟨e, he, hχ, hc⟩ := someEdge
    have h : e ∈ G.edges.filter s := List.mem_filter.mpr ⟨he, by simp [s, hc, hχ]⟩
    exact List.ne_nil_of_mem h
  rw [List.filter_filter] at few
  have hle : (G.edges.filter s).length ≤ 1 := by
    refine Nat.le_trans (filter_bound _ _ _ ?_) few
    intro e he hs
    obtain ⟨hc, hχ⟩ := Bool.and_eq_true _ _ |>.mp hs
    have hf : f e = false := by
      cases hh : f e with
      | false => rfl
      | true => exact False.elim (no ⟨e, he, hχ, hh⟩)
    simp [incl e he hχ, hc, hf]
  have hparity : bitSum s G.edges = false := ev χ
  rw [parity_length] at hparity
  have hlen : (G.edges.filter s).length = 1 := by omega
  rw [hlen] at hparity
  contradiction

theorem switches (G : Map V E) {r : E → Bool} (order : Covers G r)
    (f : E → Bool) :
    ∃ g, (∀ χ, cut G g χ = cut G f χ) ∧
      ∀ χ, Included G r χ → Present G (fun _ => true) χ → Present G g χ := by
  induction order with
  | @done r h =>
    refine ⟨f, fun _ => rfl, ?_⟩
    intro χ incl has
    obtain ⟨e, he, hc, _⟩ := has
    have bad := incl e he hc
    rw [h e he] at bad
    contradiction
  | @step r c ev degree rest ih =>
    obtain ⟨g, same, step⟩ := ih
    let L := G.edges.filter (fun e => r e && c e)
    have choice : ∃ h : E → Bool, (∀ χ, cut G h χ = cut G g χ) ∧
        (∀ e, c e = false → h e = g e) ∧
        (L.filter (fun e => !h e)).length ≤ 1 := by
      rcases small_choice L g degree with few | few
      · exact ⟨g, fun _ => rfl, fun _ _ => rfl, few⟩
      refine ⟨add g c, ?_, ?_, ?_⟩
      · intro χ
        rw [cut_add, ev χ]
        simp
      · intro e he
        simp [add, he]
      · refine Nat.le_trans (filter_bound _ _ _ ?_) few
        intro e he hm
        have hc : c e = true := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).2
        simpa [add, hc] using hm
    obtain ⟨h, hsame, unchanged, few⟩ := choice
    refine ⟨h, fun χ => (hsame χ).trans (same χ), ?_⟩
    intro χ incl has
    by_cases hit : Present G c χ
    · exact witness G r c h χ ev incl hit few
    have fixed : ∀ e ∈ G.edges, cross G χ e = true → c e = false := by
      intro e he hx
      cases val : c e with
      | false => rfl
      | true => exact False.elim (hit ⟨e, he, hx, val⟩)
    obtain ⟨e, he, hx, hg⟩ := step χ
      (fun i hi hχ => by simp [incl i hi hχ, fixed i hi hχ]) has
    exact ⟨e, he, hx, (unchanged e (fixed e he hx)).trans hg⟩

theorem connected_representative (G : Map V E) (order : Covers G (fun _ => true))
    (f : E → Bool) :
    ∃ g, Spans G g ∧ ∀ χ, cut G g χ = cut G f χ := by
  obtain ⟨g, same, hit⟩ := switches G order f
  exact ⟨g, fun χ => hit χ (fun _ _ _ => rfl), same⟩

#print axioms cut_add
#print axioms parity_length
#print axioms small_choice
#print axioms witness
#print axioms switches
#print axioms connected_representative
end PeelParity
