import Direct.FairGap

/-!
An independent statement of the superpolynomial size separation at
half the possible edges. There are N edge positions and one independent
sign bit in addition to the input coordinates J. The same rule is used
for all graphs. No partition, scan, transfer or asymptotic assumption
appears in the conclusion.
-/
open UniformBarrier Finset
noncomputable section
namespace CheckHalf
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8000

/-- Depth measured directly on an ordinary binary tree. -/
def depth {I : Type} : UniformBarrier.Tree I → ℕ
  | .leaf _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

theorem same_depth {I : Type} (T : UniformBarrier.Tree I) :
    depth T = Direct.Read.height T := by
  induction T with
  | leaf => rfl
  | ask _ _ _ l r => simp only [depth,Direct.Read.height,l,r]

/-- A positive advantage of at least 1/A is the inequality
2*A*(errors) + (inputs) ≤ A*(inputs). -/
def Separates (J : Type) [Fintype J] [DecidableEq J] (N q A a : ℕ) : Prop :=
  Fintype.card (Option J) ≤ N ∧
  ∃ f : Input (Fin N) → Input (Option J) → Bool,
    (∀ x, ∃ Q : UniformBarrier.Tree (Fin N), depth Q ≤ q ∧ ∀ y, Q.run y = f y x) ∧
    (∀ y (x : Input J), f y (Option.elim · false x) ≠ f y (Option.elim · true x)) ∧
    (∀ y, (∃ i, y i = true) → ∃ T : UniformBarrier.Tree (Option J),
      T.leaves ≤ 2*N ∧ ∀ x, T.run x = f y x) ∧
    ∀ T : UniformBarrier.Tree (Option J),
      2*A*(univ.filter fun x => T.run x ≠ f (fun _ => false) x).card +
        Fintype.card (Input (Option J)) ≤ A * Fintype.card (Input (Option J)) →
      (2*N)^a < T.leaves

def ExistsRule (N q A a : ℕ) : Prop :=
  ∃ (J : Type) (F : Fintype J) (D : DecidableEq J), @Separates J F D N q A a

theorem result {j k r N q A a : ℕ} (gap : Direct.RowPair.Gap j k r N q A a) :
    ExistsRule N q A a := by
  obtain ⟨sz,probes,balanced,cheap,hard⟩ := gap
  refine ⟨Direct.UniformCost.Width.Coord j k r,inferInstance,inferInstance,
      sz,Direct.RowPair.target j k r N,?_,balanced,cheap,hard⟩
  intro x
  obtain ⟨Q,b,h⟩ := probes x
  exact ⟨Q,by rwa [same_depth],h⟩

/-- Covers approach to the midpoint from below. -/
theorem neighborhood (A a : ℕ) :
    ∃ M L : ℕ, 2 ≤ M ∧ 2*M ≤ L ∧
      ∀ N q : ℕ, L ≤ N → 2*M*N ≤ 4*M*q+N → ExistsRule N q A a := by
  obtain ⟨j,k,L,_,p,b,g⟩ := Direct.RowPair.all_powers A a
  refine ⟨Direct.RowPair.count j k,L,p,b,?_⟩
  intro N q lo near
  obtain ⟨r,_,gap⟩ := g N q lo near
  exact result gap

/-- A single ordinary input law, including all unused coordinates. -/
theorem midpoint (A a : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, ExistsRule N (N/2) A a := by
  obtain ⟨L,g⟩ := Direct.RowPair.midpoint A a
  refine ⟨L,?_⟩
  intro N lo
  obtain ⟨j,k,r,_,_,gap⟩ := g N lo
  exact result gap

/-- At one third no weighted error convention is needed. The
nonempty case is stronger than the requirement on grids with a
clique, since any one edge in the first row pair suffices. -/
theorem third (a : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ (J : Type) (_F : Fintype J) (_D : DecidableEq J),
    Fintype.card (Option J) ≤ N ∧
    ∃ f : Input (Fin N) → Input (Option J) → Bool,
      (∀ x, ∃ Q : UniformBarrier.Tree (Fin N), depth Q ≤ N/2 ∧ ∀ y, Q.run y = f y x) ∧
      (∀ y (x : Input J), f y (Option.elim · false x) ≠ f y (Option.elim · true x)) ∧
      (∀ y, (∃ i, y i = true) → ∃ T : UniformBarrier.Tree (Option J),
        T.leaves ≤ 2*N ∧ ∀ x, T.run x = f y x) ∧
      ∀ T : UniformBarrier.Tree (Option J),
        3*(univ.filter fun x => T.run x ≠ f (fun _ => false) x).card ≤
          Fintype.card (Input (Option J)) → (2*N)^a < T.leaves := by
  obtain ⟨L,g⟩ := midpoint 3 a
  refine ⟨L,?_⟩
  intro N lo
  obtain ⟨J,F,D,sz,f,Q,B,C,H⟩ := g N lo
  refine ⟨J,F,D,sz,f,Q,B,C,?_⟩
  intro T few
  exact H T (by omega)

end CheckHalf
