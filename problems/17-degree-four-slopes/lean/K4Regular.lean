import SlopeReduction

/-!
From this directory, compile with Lean 4.19.0.
Build the imported module with `lean -o /path/to/build/SlopeReduction.olean SlopeReduction.lean`,
then run `LEAN_PATH=/path/to/build lean K4Regular.lean`.
-/

set_option autoImplicit false

namespace DegreeFourSlopes

/-- A finite simple graph is K₄-free if no four vertices have all six
mutual adjacencies. Looplessness already forces these vertices to be distinct. -/
def Graph.K4Free {V : Type} (G : Graph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → G.Adj c d → False

theorem double_triangle_one_layer {V : Type} (G : Graph V) (k : Nat)
    (a b c : Bool × V)
    (hab : (double G k).Adj a b) (hac : (double G k).Adj a c)
    (hbc : (double G k).Adj b c) :
    a.1 = b.1 ∧ a.1 = c.1 := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  rcases c with ⟨l, c⟩
  have hA := G.loopless a
  have hB := G.loopless b
  have hC := G.loopless c
  cases i <;> cases j <;> cases l <;>
    simp [Graph.Adj, double, mem_doubleNeighbors] at hab hac hbc ⊢ <;> simp_all

theorem double_adj_of_same_layer {V : Type} (G : Graph V) (k : Nat)
    (a b : Bool × V) (hLayer : a.1 = b.1) (hAdj : (double G k).Adj a b) :
    G.Adj a.2 b.2 := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at hLayer
  subst j
  cases i <;> simpa [Graph.Adj, double, mem_doubleNeighbors] using hAdj

theorem double_K4Free {V : Type} (G : Graph V) (k : Nat) (hG : G.K4Free) :
    (double G k).K4Free := by
  intro a b c d hab hac had hbc hbd hcd
  have ⟨hab', hac'⟩ := double_triangle_one_layer G k a b c hab hac hbc
  have ⟨_, had'⟩ := double_triangle_one_layer G k a b d hab had hbd
  exact hG a.2 b.2 c.2 d.2
    (double_adj_of_same_layer G k a b hab' hab)
    (double_adj_of_same_layer G k a c hac' hac)
    (double_adj_of_same_layer G k a d had' had)
    (double_adj_of_same_layer G k b c (hab'.symm.trans hac') hbc)
    (double_adj_of_same_layer G k b d (hab'.symm.trans had') hbd)
    (double_adj_of_same_layer G k c d (hac'.symm.trans had') hcd)

theorem complete_K4Free {V : Type} (G : Graph V) (k n : Nat) (hG : G.K4Free) :
    (complete G k n).K4Free := by
  induction n with
  | zero => exact hG
  | succ n ih => exact double_K4Free (complete G k n) k ih

/-- A K₄-free graph of maximum degree four embeds as an induced subgraph
of a K₄-free four-regular graph. -/
theorem K4Free_quartic_completion {V : Type} (G : Graph V)
    (hMax : ∀ v, G.degree v ≤ 4) (hG : G.K4Free) :
    ∃ H : Graph (Copies V 4), H.K4Free ∧ (∀ v, H.degree v = 4) ∧ Nonempty (Induced G H) :=
  ⟨complete G 4 4, complete_K4Free G 4 4 hG, complete_regular G 4 hMax,
    ⟨intoComplete G 4 4⟩⟩

/-- With any bound on palette size, slope drawings for K₄-free quartic
graphs imply the same bound for K₄-free graphs of maximum degree four. -/
theorem K4Free_boundedSlopes_iff_regular {R : Type} [Zero R] [OfNat R 1] [LT R]
    [Sub R] [Mul R] [Add R] (s : Nat) :
    (∀ (V : Type) (G : Graph V), G.K4Free → (∀ v, G.degree v ≤ 4) →
      ∃ palette : List (R × R), palette.length ≤ s ∧
        Nonempty (Drawing G (fun d => d ∈ palette))) ↔
    (∀ (V : Type) (G : Graph V), G.K4Free → (∀ v, G.degree v = 4) →
      ∃ palette : List (R × R), palette.length ≤ s ∧
        Nonempty (Drawing G (fun d => d ∈ palette))) := by
  constructor
  · intro h V G hG hRegular
    exact h V G hG (fun v => Nat.le_of_eq (hRegular v))
  · intro h V G hG hMax
    obtain ⟨H, hH, hRegular, ⟨f⟩⟩ := K4Free_quartic_completion G hMax hG
    obtain ⟨palette, hp, ⟨D⟩⟩ := h (Copies V 4) H hH hRegular
    exact ⟨palette, hp, ⟨D.restrict f⟩⟩

end DegreeFourSlopes

#print axioms DegreeFourSlopes.double_triangle_one_layer
#print axioms DegreeFourSlopes.complete_K4Free
#print axioms DegreeFourSlopes.K4Free_quartic_completion
#print axioms DegreeFourSlopes.K4Free_boundedSlopes_iff_regular
