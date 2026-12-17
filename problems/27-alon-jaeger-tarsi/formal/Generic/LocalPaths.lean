import Generic.Boxes
import Generic.PathFrame
import Generic.Neighbour

/-!
# Open sets of parameters and both character signs
-/
noncomputable section
namespace AJT.Weights.Path
open Finset Polynomial

variable {A D R S : Type} [Fintype A] [Fintype R] [Fintype S]
  {p h : ℕ} [NeZero p] {z : ℝ}

def rowsAt (M : R → A → ℝ[X]) (x : ℝ) (i : R) (a : A) := (M i a).eval x

def Feasible (M : R → A → ℝ) (T : S → A → ℝ) : Prop :=
  ∃ w : A → ℝ, (∀ i, pairing (M i) w = 0) ∧ ∀ j, 0 < pairing (T j) w

lemma persistent (M : R → A → ℝ[X]) (T : S → A → ℝ[X]) (c : ℝ)
    (reg : FullRows (rowsAt M c)) (start : Feasible (rowsAt M c) (rowsAt T c)) :
    Near c (fun x => Feasible (rowsAt M x) (rowsAt T x)) := by
  obtain ⟨w,hw,tw⟩ := start
  obtain ⟨v,ev,hv⟩ := through M c reg w hw
  have test (j : S) : Near c (fun x => 0 < (act T v j).eval x) := by
    apply positive
    simp only [act,eval_finset_sum,eval_mul,ev]
    exact tw j
  apply (Near.all test).imp
  intro x hx
  refine ⟨fun a => (v a).eval x, fun i => ?_, fun j => ?_⟩
  · have eq := congrArg (eval x) (hv i)
    simpa only [act,eval_finset_sum,eval_mul,eval_zero,pairing,rowsAt] using eq
  simpa only [act,eval_finset_sum,eval_mul,pairing,rowsAt] using hx j

lemma Balanced.neg [Fact p.Prime] (l : A → ZMod p) (v : A → D → ℝ) (b : ZMod p)
    (hb : Balanced (wave z) l v b) : Balanced (wave z) l v (-b) := by
  obtain ⟨w,u,pos,same,cancel⟩ := hb
  refine ⟨w,u,pos,same,fun i j t => ?_⟩
  rw [← cancel i j (-t)]
  apply Fintype.sum_congr
  intro a
  rw [show l a * -b + t = -(l a*b + -t) by ring,wave_even]

lemma positive_half [Fact p.Prime] (odd : p = 2*h+1) (l : A → ZMod p) (u : A → D → ℝ[X])
    (ok : ∀ j : Fin h, Near (node j) (fun t =>
      Balanced (wave z) l (evalDir u t) ((j.val+1 : ℕ) : ZMod p))) (m : ℕ)
    (b : ZMod p) (hb : b ≠ 0) :
    ∃ x : Fin m → ℝ, Function.Injective x ∧
      ∀ i, Balanced (wave z) l (evalDir u (x i)) b := by
  obtain ⟨j,le,hb'⟩ := half_nat odd b
  cases j with
  | zero => simp [hb] at hb'
  | succ j =>
    obtain ⟨x,hx,hn⟩ := (ok ⟨j,le⟩).pick m
    refine ⟨x,hx,fun i => ?_⟩
    rcases hb' with e | e
    · rw [e]
      exact hn i
    rw [e]
    exact Balanced.neg _ _ _ (hn i)

/-- Two consecutive translates suffice for the real recurrence. -/
lemma all_shifts (odd : p = 2*h+1) (eq : C z (h+1) = C z h)
    (l : A → ZMod p) (w : A → ℝ)
    (zero : ∑ i, w i * wave z (l i + 0) = 0)
    (one : ∑ i, w i * wave z (l i + 1) = 0) (t : ZMod p) :
    ∑ i, w i * wave z (l i + t) = 0 := by
  have aux (k : ℕ) : ∑ i, w i * wave z (l i + (k : ZMod p)) = 0 := by
    induction k using Nat.twoStepInduction with
    | zero => simpa only [Nat.cast_zero] using zero
    | one => simpa only [Nat.cast_one] using one
    | more n a b =>
      have step (i : A) :
          w i * wave z (l i + (↑(n+2) : ZMod p)) =
          z * (w i * wave z (l i + (↑(n+1) : ZMod p))) -
          w i * wave z (l i + (n : ZMod p)) := by
        have h' := wave_step z odd eq (l i + (↑(n+1) : ZMod p))
        rw [add_assoc,← Nat.cast_succ, show l i + (↑(n+1) : ZMod p) - 1 =
          l i + (n : ZMod p) by rw [Nat.cast_succ]; ring] at h'
        linear_combination w i * h'
      simp_rw [step]
      rw [sum_sub_distrib,← mul_sum,b,a,mul_zero,sub_zero]
  simpa only [ZMod.natCast_zmod_val] using aux t.val

#print axioms persistent
#print axioms all_shifts
end AJT.Weights.Path
