import Sharp.Angles
import Sharp.Block
import Sharp.Gram

/-!
# Three slots per dimension

Each nonzero field letter occurs in two slots, and the zero
letter has a full basis. The calculation works on a whole interval
around the matching attached to each frequency.
-/
namespace AJT.Weights.Path.Sharp
open Finset Polynomial
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {z : ℝ}
abbrev D (h : ℕ) := Double (Fin h)
abbrev Slot (h : ℕ) := D h ⊕ (D h × Bool)

def signed (a : D h) (s : Bool) : ZMod p :=
  if s then -arg (idx a) else arg (idx a)

def labels : Slot h → ZMod p := Sum.elim (fun _ => 0) (fun a => signed a.1 a.2)
def freq (b : ZMod p) (i : Fin h) := arg i * b
def cosines (z : ℝ) (b : ZMod p) (i : Fin h) := wave z (freq b i)
def sines (z : ℝ) (b : ZMod p) (i : Fin h) := sine z (freq b i)

def cols (u : D h → D h → ℝ) (T : Fin h → Fin h → ℝ) (s : Fin h → ℝ) :
    Slot h → D h → ℝ :=
  Sum.elim u (fun a => dir T s a.1 a.2)

def pairs (T : Fin h → Fin h → ℝ) (s w : Fin h → ℝ) (z : ℝ) (b t : ZMod p)
    (i j : D h) (a : D h) :=
  ∑ v, w (idx a) * dir T s a v i * dir T s a v j * wave z (signed a v*b+t)

lemma same_pair (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (T : Fin h → Fin h → ℝ) (s w : Fin h → ℝ) (b t : ZMod p)
    (i j : D h) (same : i.isLeft = j.isLeft) :
    (∑ a, pairs T s w z b t i j a) =
      -block T s w (cosines z b) i j * wave z t := by
  rw [block,if_pos same,← neg_mul,neg_neg,mul_sum,sum_mul]
  apply Fintype.sum_congr
  intro a
  have add := wave_add z odd root t (arg (idx a) * b)
  rw [add_comm t, sub_eq_add_neg,add_comm t] at add
  rcases i with i|i <;> rcases j with j|j <;> try contradiction
  · simp [pairs,Fintype.sum_bool,signed,dir,part,cosines,freq]
    linear_combination (w (idx a) * U T a i * U T a j) * add
  simp [pairs,Fintype.sum_bool,signed,dir,part,cosines,freq]
  linear_combination (w (idx a) * s (idx a) ^ 2 * V T a i * V T a j) * add

lemma cross_pair (T : Fin h → Fin h → ℝ) (s w : Fin h → ℝ) (b t : ZMod p)
    (i j : Fin h) (t01 : t=0 ∨ t=1)
    (orth : ∃ y, ∀ i, w i * s i * sines z b i = y) :
    ∑ a, pairs T s w z b t (.inl i) (.inr j) a = 0 := by
  rcases t01 with rfl | rfl
  · apply sum_eq_zero
    intro a _
    simp [pairs,Fintype.sum_bool,signed,dir,wave_even]
  obtain ⟨y,hy⟩ := orth
  rw [← mul_zero (-y),← orthogonal T i j,mul_sum]
  apply Fintype.sum_congr
  intro a
  rw [pairs,Fintype.sum_bool]
  have n : -(arg (idx a) * b)+1 = -(arg (idx a) * b-1) := by ring
  simp only [signed,Bool.false_eq_true,if_false,if_true,neg_mul,n,wave_even,dir,
    Sum.elim_inl,Sum.elim_inr]
  have e := hy (idx a)
  unfold sines freq sine at e
  linear_combination -(U T a i * V T a j) * e

lemma pair_sum (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (T : Fin h → Fin h → ℝ) (s w : Fin h → ℝ) (b t : ZMod p)
    (i j : D h) (t01 : t=0 ∨ t=1)
    (orth : ∃ y, ∀ i, w i * s i * sines z b i = y) :
    (∑ a, pairs T s w z b t i j a) =
      -block T s w (cosines z b) i j * wave z t := by
  by_cases side : i.isLeft = j.isLeft
  · exact same_pair odd root T s w b t i j side
  rw [block,if_neg side,neg_zero,zero_mul]
  rcases i with i|i <;> rcases j with j|j <;> try contradiction
  · exact cross_pair T s w b t i j t01 orth
  rw [← cross_pair T s w b t j i t01 orth]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro v
  ring

lemma cancel (odd : p = 2*h+1) (root : C z (h+1) = C z h)
    (T : Fin h → Fin h → ℝ) (s w : Fin h → ℝ) (b : ZMod p)
    (orth : ∃ y, ∀ i, w i * s i * sines z b i = y)
    (wp : ∀ i, 0 < w i)
    (pd : GramOn univ (block T s w (cosines z b))) :
    Balanced (wave z) labels (cols unitVec T s) b := by
  obtain ⟨r,u,rp,gram1,span⟩ := gram pd
  let wt : Slot h → ℝ := Sum.elim r (fun a => w (idx a.1))
  refine ⟨wt,cols u T s,?_,?_,?_⟩
  · rintro (a|a)
    · exact rp _
    exact wp _
  · intro f a
    constructor
    · rintro ⟨i|i,e,t⟩
      · by_contra! no
        exact t ((span f).mpr (fun j => no (.inl j) e) i)
      exact ⟨.inr i,e,t⟩
    rintro ⟨i|i,e,t⟩
    · by_contra! no
      exact t ((span f).mp (fun j => no (.inl j) e) i)
    exact ⟨.inr i,e,t⟩
  intro i j
  have aux (t : ZMod p) (t01 : t=0 ∨ t=1) :
      ∑ a, wt a * cols u T s a i * cols u T s a j *
        wave z (labels a*b+t) = 0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    change (∑ a, r a * u a i * u a j * wave z (0*b+t)) +
      (∑ a, pairs T s w z b t i j a) = 0
    rw [zero_mul,zero_add,← sum_mul,gram1,pair_sum odd root T s w b t i j t01 orth]
    ring
  exact all_shifts odd root (fun a => labels a * b) (fun a => wt a * cols u T s a i * cols u T s a j)
    (aux _ (.inl rfl)) (aux _ (.inr rfl))

#print axioms cancel
end
end AJT.Weights.Path.Sharp
