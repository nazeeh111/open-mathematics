import Sharp.Cancel

/-!
# A polynomial path realizing the matchings

Only the matching matrix and the signs of the lower block
have to be interpolated. The weights may be chosen anew for each
frequency. Their common denominator can be cleared polynomially.
-/
namespace AJT.Weights.Path.Sharp
open Finset Polynomial
noncomputable section

variable {p h : ℕ} [Fact p.Prime] {z : ℝ}

def curve (T : Fin h → Fin h → ℝ[X]) (s : Fin h → ℝ[X]) :
    Slot h → D h → ℝ[X] :=
  Sum.elim (fun i j => Polynomial.C (unitVec i j)) (fun a => dir T s a.1 a.2)

lemma curve_eval (T : Fin h → Fin h → ℝ[X]) (s : Fin h → ℝ[X]) (x : ℝ) :
    evalDir (curve T s) x = cols unitVec (evalDir T x) (atVal s x) := by
  funext a i
  rcases a with l|⟨a,b⟩
  · simp [evalDir,curve,cols]
  rcases i with i|i <;> rcases a with a|a <;> cases b <;>
    simp [evalDir,curve,cols,atVal,dir,U,V,apply_ite (eval x)]

lemma dual (T : Fin h → Fin h → ℝ[X]) (s : Fin h → ℝ[X]) (x : ℝ) :
    Dual (evalDir (curve T s) x) := by
  rw [curve_eval]
  refine ⟨Sum.elim unitVec (fun _ _ => 0),?_⟩
  intro i j
  simp [Fintype.sum_sum_type,unitVec,cols,ite_mul]
  first | exact eq_comm | split_ifs <;> simp_all

lemma open_matching (odd : p=2*h+1) (root : C z (h+1) = C z h)
    (b : ZMod p) (r : Fin h → Fin h) (e w : Fin h → ℝ)
    (ir : Function.Involutive r) (ee : ∀ i, e i*e i=1)
    (wp : ∀ i, 0 < w i) (mix : ∀ i, w i*e i*sines z b i = 1)
    (neg : ∀ i, w i*cosines z b i + w (r i)*cosines z b (r i) < 0)
    (T : Fin h → Fin h → ℝ[X]) (s : Fin h → ℝ[X]) (x : ℝ)
    (tv : evalDir T x = matchAt r) (sv : atVal s x=e) :
    Near x (fun y => Balanced (wave z) labels (evalDir (curve T s) y) b) := by
  let M := block T s (weight s e w) (fun i => Polynomial.C (cosines z b i))
  have wv := center_weight s e w ee x sv
  have atC (i j : D h) :
      (M i j).eval x = block (matchAt r) e w (cosines z b) i j := by
    unfold M
    rw [eval_block,tv,sv,wv]
  obtain ⟨h₀,h₁⟩ := matched r ir e w (cosines z b) ee neg
  have good : Near x (fun y => GramOn univ (fun i j => (M i j).eval y)) := by
    apply near_gram
    · intro y i j
      exact congrArg (eval y) (symm T s (weight s e w) _ i j)
    · intro i _ j _ n
      rw [atC,h₀ i j n]
    intro i _
    rw [atC]
    exact h₁ i
  have pos (i : Fin h) : Near x (fun y => 0 < atVal (weight s e w) y i) := by
    exact positive _ (show 0 < atVal (weight s e w) x i by rw [wv]; exact wp i)
  apply (good.and (Near.all pos)).imp
  rintro y ⟨g,q⟩
  rw [curve_eval]
  apply cancel odd root _ _ _ b (mixed s e w _ ee mix y) q
  simpa only [M,eval_block] using g

theorem family (odd : p = 2*h+1) (hh : 1 ≤ h) :
    ∃ n : ℕ, ∀ L : ℕ, 0 < L →
      Nonempty (Frame (ZMod p) (Fin (L+n) × Slot h) (D h × Fin L)) := by
  obtain ⟨z,lt,root,decr⟩ := decreasing_root h hh
  choose r e w ir ee wp mix neg using
    fun i : Fin h => pairing odd root decr (arg i) (arg_ne odd i)
  let T (i j : Fin h) := interp (fun k => matchAt (r k) i j)
  let s (i : Fin h) := interp (fun k => e k i)
  let A := curve T s
  let n := univ.sup (fun a => univ.sup (fun i => (A a i).natDegree))
  have deg (a : Slot h) (i : D h) : (A a i).natDegree ≤ n := by
    exact (le_sup (f:=fun j => (A a j).natDegree) (mem_univ i)).trans
      (le_sup (f:=fun b => univ.sup (fun j => (A b j).natDegree)) (mem_univ a))
  refine ⟨n,fun L hL => make_frame hL (wave z) (wave_mean z odd root lt.ne) (wave_zero z)
    labels A deg (dual T s) ?_⟩
  apply positive_half odd
  intro i
  have te : evalDir T (node i) = matchAt (r i) := by
    funext j k
    exact interp_at (fun a => matchAt (r a) j k) i
  have se : atVal s (node i) = e i := by
    funext j
    exact interp_at (fun a => e a j) i
  exact open_matching odd root (arg i) (r i) (e i) (w i)
    (ir i) (ee i) (wp i) (mix i) (neg i) T s (node i) te se

lemma slot_ratio (h : ℕ) : Fintype.card (Slot h) = 3 * Fintype.card (D h) := by
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  ring

#print axioms family
end
end AJT.Weights.Path.Sharp
