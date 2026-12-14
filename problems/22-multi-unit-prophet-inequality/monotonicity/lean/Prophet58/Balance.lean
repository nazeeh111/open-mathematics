import Prophet58.Locus
import Prophet58.PositiveExtension
import Mathlib.Topology.ContinuousMap.Algebra

/-!
Use the Riesz extension theorem to allocate a prescribed continuous
supply. An array of test functions is positive on the unit interval.
Its value on a supporting-line array is prescribed by the root alone.
-/

namespace Prophet58.Threshold
noncomputable section
open Set

abbrev Test := C(ℝ,ℝ)
abbrev Probe := Test →ₗ[ℝ] ℝ

def Positive (F : Probe) := ∀ h : Test, (∀ q ∈ unit, 0 ≤ h q) → 0 ≤ F h

def cells (D : Table) (j b : ℕ) : Test :=
  ⟨cell D j b,(cell_cont j b).comp (continuous_const.prodMk continuous_id)⟩

def budget (k m : ℕ) : Probe where
  toFun h := supply k m h
  map_add' h g := supply_add k m h.continuous g.continuous
  map_smul' c h := supply_mul k m c h

def requirement (k M : ℕ) : Table × Test →ₗ[ℝ] (Index k M → Test) where
  toFun x i := cells x.1 i.1 i.2 + x.2
  map_add' x y := by
    ext i q
    change cell (x.1+y.1) i.1 i.2 q + (x.2 q+y.2 q) =
      cell x.1 i.1 i.2 q+x.2 q+(cell y.1 i.1 i.2 q+y.2 q)
    rw [cell_add]
    ring
  map_smul' c x := by
    ext i q
    change cell (c • x.1) i.1 i.2 q + c*x.2 q = c*(cell x.1 i.1 i.2 q+x.2 q)
    rw [cell_mul,mul_add]

def payable (k m : ℕ) (l : ℝ) : Table × Test →ₗ[ℝ] ℝ where
  toFun x := l*x.1 k (m+1) + budget k m x.2
  map_add' x y := by
    change l*(x.1 k (m+1)+y.1 k (m+1)) + budget k m (x.2 + y.2) = _
    rw [map_add]
    ring
  map_smul' c x := by
    change l*(c*x.1 k (m+1)) + budget k m (c • x.2) =
      c*(l*x.1 k (m+1) + budget k m x.2)
    rw [map_smul,smul_eq_mul]
    ring

def polars (k M : ℕ) : ConvexCone ℝ (Index k M → Test) where
  carrier := {S | ∀ i q, q ∈ unit → 0 ≤ S i q}
  smul_mem' _ hc _ h i q hq := mul_nonneg hc.le (h i q hq)
  add_mem' _ hx _ hy i q hq := add_nonneg (hx i q hq) (hy i q hq)

theorem zero_cell (j b : ℕ) (q : ℝ) : cell 0 j b q = 0 := by
  cases j <;> cases b <;> simp [cell,prev,mix]

theorem cover_cone (k M : ℕ) (S : Index k M → Test) :
    ∃ x, requirement k M x + S ∈ polars k M := by
  have h : ∀ i, ∃ b : ℝ, ∀ q ∈ unit, b ≤ S i q := by
    intro i
    obtain ⟨q,_,hq⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (S i).continuous.continuousOn
    exact ⟨S i q, fun x hx => hq hx⟩
  choose b hb using h
  let a := Finset.univ.inf' Finset.univ_nonempty b
  refine ⟨⟨0,ContinuousMap.const ℝ (-a)⟩,?_⟩
  intro i q hq
  change 0 ≤ cell 0 i.1 i.2 q + (-a) + S i q
  rw [zero_cell,zero_add,neg_add_eq_sub,sub_nonneg]
  exact (Finset.inf'_le b (Finset.mem_univ i)).trans (hb _ _ hq)

variable {k m M : ℕ}

theorem Maximizer.pays (A : Maximizer k m) (x : Table × Test)
    (hx : requirement k (m+1) x ∈ polars k (m+1)) :
    0 ≤ payable k m (supply k m A.f) x := by
  have c : Continuous ((-1:ℝ) • (x.2 : ℝ → ℝ)) := continuous_const.mul x.2.continuous
  have e : Under k (m+1) x.1 ((-1:ℝ) • (x.2 : ℝ → ℝ)) := by
    intro j hj b hb q hq
    let i : Index k (m+1) := (⟨j,by omega⟩,⟨b,by omega⟩)
    have d : 0 ≤ cell x.1 j b q + x.2 q := hx i q hq
    change -1*x.2 q ≤ _
    linarith
  have g := A.certificate _ _ c e
  rw [supply_mul] at g
  change 0 ≤ supply k m A.f * x.1 k (m+1) + supply k m x.2
  linarith only [g]

def component (i : Index k M) : Test →ₗ[ℝ] (Index k M → Test) where
  toFun f j := if i = j then f else 0
  map_add' x y := by funext j; simp; split <;> simp
  map_smul' c x := by funext j; simp

theorem total_identity (y : Index k M → Test) :
    ∑ i : Index k M, component i (y i) = y := by
  funext j
  rw [Finset.sum_apply]
  simp [component]

structure Balanced (A : Maximizer k m) where
  F : Index k (m+1) → Probe
  positive : ∀ i, Positive (F i)
  constant : ∀ g : Test, ∑ i, F i g = supply k m g
  root : ∀ D : Table, ∑ i, F i (cells D i.1 i.2) = supply k m A.f * D k (m+1)

theorem balanced (A : Maximizer k m) : Nonempty (Balanced A) := by
  obtain ⟨G,hG,hp⟩ := extend_image (requirement k (m+1)) (payable k m (supply k m A.f))
    (polars k (m+1)) (fun _ _ _ => le_rfl) A.pays (cover_cone k (m+1))
  let F := fun i : Index k (m+1) => G.comp (component i)
  have t : ∀ y, ∑ i, F i (y i) = G y := by
    intro y
    simp only [F,LinearMap.comp_apply,← map_sum,total_identity]
  refine ⟨⟨F,?_,?_,?_⟩⟩
  · intro i f hf
    apply hp
    intro j q hq
    change 0 ≤ (if i=j then f else (0:Test)) q
    split
    · exact hf q hq
    · exact le_rfl
  · intro g
    rw [t (fun _ => g)]
    have h : requirement k (m+1) (0,g) = fun _ => g := by
      ext i q
      change cell 0 i.1 i.2 q + g q = g q
      rw [zero_cell,zero_add]
    rw [← h,hG]
    change supply k m A.f * 0 + supply k m g = _
    ring
  · intro D
    rw [t (fun i => cells D i.1 i.2)]
    have h : requirement k (m+1) (D,0) = fun i => cells D i.1 i.2 := by
      funext i
      exact add_zero _
    rw [← h,hG]
    change supply k m A.f * D k (m+1) + budget k m 0 = _
    rw [map_zero,add_zero]

end
end Prophet58.Threshold
