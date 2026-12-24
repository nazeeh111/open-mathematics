import Cubic.Single
import Cubic.LocalCases
import Cubic.SpecFour
import Cubic.NormFour
import Cubic.NormTransport

/-! The combinatorial induction. Vertices are never removed from their
ambient type. The induction parameter is the number of surviving edges. -/

noncomputable section
namespace Cubic
open Edges Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {E : Edges V} {W : Matrix S S ℝ} {μ : S → ℝ} {κ σ : Price S} {η : ℝ} {m : V → S → ℝ}

/-- Input needed from the calculation when two neighbouring vertices on
distinct, disjoint triangles are deleted at once. -/
def PairRule (V : Type*) [Fintype V] [DecidableEq V] (W : Matrix S S ℝ)
    (μ : S → ℝ) (κ : Price S) (η : ℝ) : Prop :=
  ∀ {E : Edges V} {m : V → S → ℝ} {w t : V},
    Valid E m μ → E.Pair w t →
    (∀ (F : Edges V) (n : V → S → ℝ), F.card < E.card → Valid F n μ →
      part F W n ≤ η ^ F.triangles.card * bound κ F n) → part E W m ≤ η ^ E.triangles.card * bound κ E m

omit [DecidableEq S] in
private lemma no_edges (m : V → S → ℝ) (W : Matrix S S ℝ) (κ : Price S) :
    part (∅ : Edges V) W m = bound κ ∅ m := by
  simp only [part, prod_empty, mul_one, bound, isoFee, deg, inc, filter_empty, card_empty, if_true]
  exact (Fintype.prod_sum m).symm

/-- A local proof of the edge product bound assuming only the listed
price and moment inequalities and the adjacent-pair calculation. -/
theorem induction_bound (h : Normal W μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hr : ProductRule (V ⊕ (V × V)) S)
    (hpairs : PairRule V W μ κ η) (hfour : 1 ≤ η ^ 4 * κ μ μ 3 3 ^ 6) (hv : Valid E m μ) :
    part E W m ≤ η ^ E.triangles.card * bound κ E m := by
  induction hn : E.card using Nat.strong_induction_on generalizing E m with
  | h n ih =>
    have small (F : Edges V) (n' : V → S → ℝ) (lt : F.card < E.card) (hf : Valid F n' μ) :
        part F W n' ≤ η ^ F.triangles.card * bound κ F n' := by
      exact ih F.card (lt.trans_eq hn) hf rfl
    by_cases empty : E = ∅
    · subst E
      rw [triangles_empty,card_empty,pow_zero,one_mul,no_edges]
    by_cases ht : ∃ v, E.Tri v
    · rcases cases_of_tri hv.simple hv.capped ht with
        ⟨w, hw, clean⟩ | ⟨D,hD⟩ | ⟨w,t,hwt⟩
      · have eq := (hv.tri w hw).1
        exact one_step h hv hp hb hr (w := w) (eq.symm ▸ (by decide : 0 < 3))
          (fun i => (hv.capped i).trans_eq eq.symm) clean small
      · obtain ⟨lt, hval, hm, hcost⟩ := four_step hv κ h.prob hD
        have hres := small _ _ lt hval
        have hnn : 0 ≤ part (outside E D) W m :=
          sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun v _ => hv.nn v (f v))
            (prod_nonneg fun _ _ => h.nonneg _ _)
        calc
          _ ≤ part (outside E D) W m := remove_four h hv.simple m hv.nn D hD.1 hD.2 hm
          _ ≤ η ^ (outside E D).triangles.card * bound κ (outside E D) m := hres
          _ ≤ (η ^ 4 * κ μ μ 3 3 ^ 6) *
                (η ^ (outside E D).triangles.card * bound κ (outside E D) m) :=
            le_mul_of_one_le_left (hnn.trans hres) hfour
          _ = _ := by rw [triangles_four hD, hcost, pow_add]; ac_rfl
      · exact hpairs hv hwt small
    · obtain ⟨⟨a,b⟩, hab⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨w, _, hmax⟩ := exists_max_image univ E.deg ⟨a,mem_univ a⟩
      have hadj : E.Adj a b := Or.inl hab
      have hpw : 0 < E.deg w := hadj.pos.trans_le (hmax a (mem_univ a))
      have clear : E.Clear w := fun v _ hv' => ht ⟨v, hv'.mono (drop_sub E w)⟩
      exact one_step h hv hp hb hr hpw (fun i => hmax i (mem_univ i)) clear small

theorem homogeneous_bound (h : Normal W μ) (hp : Prices κ μ)
    (hb : SingleBounds κ σ W μ η) (hr : ProductRule (V ⊕ (V × V)) S)
    (hpairs : PairRule V W μ κ η) (hfour : 1 ≤ η ^ 4 * κ μ μ 3 3 ^ 6) (h9 : (κ μ μ 3 3) ^ 9 = K W μ)
    (he : E.Simple) (h3 : E.CubicGraph) :
    (part E W (fun _ => μ)) ^ 6 ≤ (η ^ E.triangles.card) ^ 6 * (K W μ) ^ Fintype.card V := by
  have hv : Valid E (fun _ => μ) μ :=
    ⟨he, fun v => (h3 v).le, fun _ => h.mass, fun v _ => ⟨h3 v, rfl⟩⟩
  exact cubic_of_bound h he h3 h9 (induction_bound h hp hb hr hpairs hfour hv)

end Cubic
