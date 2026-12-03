import PaletteIncidence

/-! Gluing star-colored halves of a vertex cut, with an individual pendant
vertex for each named cut edge in each half. Edges need not be simple. -/
namespace StarCutGluing

open PaletteIncidence
variable {V E C : Type}
variable (ends : E → V × V) (side : V → Bool)

def Present (b : Bool) (i : E) : Prop :=
  side (ends i).1 = b ∨ side (ends i).2 = b

abbrev HalfEdge (b : Bool) := {i : E // Present ends side b i}

/-- Each kept endpoint is an original vertex. Each removed endpoint of a
present edge becomes a leaf indexed by that edge. -/
def endpoint (b : Bool) (i : E) (v : V) : V ⊕ E :=
  if side v = b then .inl v else .inr i

def halfEnds (b : Bool) (i : HalfEdge ends side b) : (V ⊕ E) × (V ⊕ E) :=
  (endpoint side b i.val (ends i.val).1, endpoint side b i.val (ends i.val).2)

def Star (ep : E → V × V) (c : E → C) : Prop := Proper ep c ∧ NoAlternation ep c

/-- For a middle cut edge, two other edges at opposite endpoints carry
different colors. Other cut edges at those vertices count as flanks. -/
def DisjointFlanks (color : E → C) : Prop :=
  ∀ ⦃i j k x u v w⦄, Arc ends i x u → Arc ends j u v → Arc ends k v w →
    side u ≠ side v → i ≠ j → j ≠ k → color i ≠ color k

private theorem present_of_arc {i x y b} (hi : Arc ends i x y)
    (hb : side x = b ∨ side y = b) : Present ends side b i := by
  rcases hi with h | h <;> simp only [Present, h]
  · exact hb
  · exact hb.elim Or.inr Or.inl

private theorem project_arc {i x y b} (hi : Arc ends i x y) (h : Present ends side b i) :
    Arc (halfEnds ends side b) ⟨i,h⟩ (endpoint side b i x) (endpoint side b i y) := by
  rcases hi with hxy | hxy
  · left; simp [halfEnds,hxy]
  · right; simp [halfEnds,hxy]

private theorem proj_ne {x y : V} (h : x ≠ y) (i : E) (b : Bool) :
    endpoint side b i x ≠ .inl y := by
  unfold endpoint
  split <;> simp [h]

private theorem project_window {x u v w y : V}
    (h : Window x u v w y) (i l : E) (b : Bool) :
    Window (endpoint side b i x) (.inl u) (.inl v) (.inl w) (endpoint side b l y) := by
  obtain ⟨xu,xv,xw,uv,uw,uy,vw,vy,wy⟩ := h
  exact ⟨proj_ne side xu _ _,proj_ne side xv _ _,proj_ne side xw _ _,
    fun eq => uv (Sum.inl.inj eq),fun eq => uw (Sum.inl.inj eq),
    (proj_ne side uy.symm _ _).symm,fun eq => vw (Sum.inl.inj eq),
    (proj_ne side vy.symm _ _).symm,(proj_ne side wy.symm _ _).symm⟩

private theorem edge_ne {i j x u v} (a : Arc ends i x u) (b : Arc ends j u v)
    (h : x ≠ v) : i ≠ j := by
  rintro rfl
  rcases a with a | a <;> rcases b with b | b <;>
    have eq := a.symm.trans b <;> simp_all

/-- If a common edge labeling gives a proper star coloring on the two
pendant halves, disjoint flanks guarantee a proper star coloring on the
original graph. The proof projects every relevant path or four-cycle. -/
theorem glue_restrictions (color : E → C)
    (halves : ∀ b, Star (halfEnds ends side b) (fun i => color i.val))
    (disjoint : DisjointFlanks ends side color) : Star ends color := by
  constructor
  · intro i j x y z hi hj hij
    let b := side x
    have ix := present_of_arc ends side hi (Or.inl (b := side y = b) rfl)
    have jx := present_of_arc ends side hj (Or.inl (b := side z = b) rfl)
    have ai := project_arc ends side hi ix
    have aj := project_arc ends side hj jx
    simp only [endpoint, b] at ai aj
    exact (halves _).1 ai aj (fun h => hij (congrArg Subtype.val h))
  · intro i j k l x u v w y ai aj ak al path eq₁ eq₂
    by_cases huv : side u = side v
    · by_cases hvw : side v = side w
      · let b := side v
        have hu : side u = b := huv
        have hv : side v = b := rfl
        have hw : side w = b := hvw.symm
        have ie := present_of_arc ends side ai (Or.inr hu)
        have je := present_of_arc ends side aj (Or.inl hu)
        have ke := present_of_arc ends side ak (Or.inl hv)
        have le := present_of_arc ends side al (Or.inl hw)
        have pi := project_arc ends side ai ie
        have pj := project_arc ends side aj je
        have pk := project_arc ends side ak ke
        have pl := project_arc ends side al le
        have at_u (e : E) : endpoint side b e u = .inl u := by simp [endpoint,hu]
        have at_v (e : E) : endpoint side b e v = .inl v := by simp [endpoint,hv]
        have at_w (e : E) : endpoint side b e w = .inl w := by simp [endpoint,hw]
        rw [at_u] at pi
        rw [at_u,at_v] at pj
        rw [at_v,at_w] at pk
        rw [at_w] at pl
        exact (halves _).2 pi pj pk pl (project_window side path i l b) eq₁ eq₂
      · exact disjoint aj ak al hvw (edge_ne ends aj ak path.2.2.2.2.1)
          (edge_ne ends ak al path.2.2.2.2.2.2.2.1) eq₂
    · exact disjoint ai aj ak huv (edge_ne ends ai aj path.2.1)
        (edge_ne ends aj ak path.2.2.2.2.1) eq₁

/-- Select the color from the half containing the first endpoint. -/
def gluedColor (dye : (b : Bool) → HalfEdge ends side b → C) (i : E) : C :=
  dye (side (ends i).1) ⟨i, Or.inl rfl⟩

/-- Both pendant copies of a cut edge have one common color. -/
def Agree (dye : (b : Bool) → HalfEdge ends side b → C) : Prop :=
  ∀ i, side (ends i).1 ≠ side (ends i).2 →
    dye (side (ends i).1) ⟨i,Or.inl rfl⟩ = dye (side (ends i).2) ⟨i,Or.inr rfl⟩

private theorem dye_eq {dye : (b : Bool) → HalfEdge ends side b → C}
    {b c : Bool} {i : E} (h : b = c) (hb : Present ends side b i)
    (hc : Present ends side c i) : dye b ⟨i,hb⟩ = dye c ⟨i,hc⟩ := by
  cases h
  rfl

/-- On every internal or pendant edge, the constructed coloring recovers its half color. -/
theorem recover_half {dye : (b : Bool) → HalfEdge ends side b → C}
    (agree : Agree ends side dye) (b : Bool) (i : HalfEdge ends side b) :
    gluedColor ends side dye i.val = dye b i := by
  obtain ⟨i,hi⟩ := i
  unfold gluedColor
  rcases hi with h | h
  · exact dye_eq ends side h _ _
  · by_cases same : side (ends i).1 = side (ends i).2
    · exact dye_eq ends side (same.trans h) _ _
    · exact (agree i same).trans (dye_eq ends side h _ _)

/-- Opposite flank colors can be compared directly in their respective halves. -/
def HalfFlanks (dye : (b : Bool) → HalfEdge ends side b → C) : Prop :=
  ∀ ⦃i j k x u v w⦄ (ai : Arc ends i x u) (_aj : Arc ends j u v) (ak : Arc ends k v w),
    side u ≠ side v → i ≠ j → j ≠ k →
    dye (side u) ⟨i,present_of_arc ends side ai (Or.inr rfl)⟩ ≠
    dye (side v) ⟨k,present_of_arc ends side ak (Or.inl rfl)⟩

/-- Two agreeing star-colored pendant halves with disjoint opposite flank colors
yield a proper star coloring extending both half colorings on every edge ID. -/
theorem glue_pendant_halves (dye : (b : Bool) → HalfEdge ends side b → C)
    (agree : Agree ends side dye) (halves : ∀ b, Star (halfEnds ends side b) (dye b))
    (disjoint : HalfFlanks ends side dye) :
    ∃ color : E → C, Star ends color ∧
      ∀ (b : Bool) (i : HalfEdge ends side b), color i.val = dye b i := by
  refine ⟨gluedColor ends side dye, ?_, recover_half ends side agree⟩
  apply glue_restrictions
  · intro b
    have hr : (fun i : HalfEdge ends side b => gluedColor ends side dye i.val) = dye b :=
      funext (recover_half ends side agree b)
    rw [hr]
    exact halves b
  · intro i j k x u v w ai aj ak huv hij hjk
    have hi := present_of_arc ends side ai (Or.inr (a := side x = side u) rfl)
    have hk := present_of_arc ends side ak (Or.inl (b := side w = side v) rfl)
    have ri := recover_half ends side agree (side u) ⟨i,hi⟩
    have rk := recover_half ends side agree (side v) ⟨k,hk⟩
    exact fun eq => disjoint ai aj ak huv hij hjk (ri.symm.trans (eq.trans rk))

#print axioms glue_pendant_halves
end StarCutGluing
