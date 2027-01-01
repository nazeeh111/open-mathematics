import Direct.RepeatPruneMass
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting skipped tests on a fixed input

A policy sees the original address, the retained face and the current
question. It can skip a test for any reason. A separate flag says whether
that skip is billed. Every skip consumes a coin, including an unbilled one.

We list occurrences, so even identical records from different branches
count separately. For a fixed input only one retained answer is possible.
A skip permits both answers. The resulting bound works for every
nonnegative function of the number of previous skips. It needs neither
fresh labels nor a consistency assumption on a collection of faces.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Repetition.CoinPath
open Cut Prune

inductive Step where
  | keep
  | skip (bill : Bool)

/-- Decisions are made before choosing a promoted child. -/
abbrev Plan (I : Type) := List Bool → Face I → I → Step

/-- Each entry represents one billed occurrence in the original tree. -/
structure Entry (I : Type) where
  address : List Bool
  face : Face I
  label : I
  prior : ℕ

variable {I : Type}

/-- Sum over list positions, preserving multiplicities. -/
def total {α : Type} (L : List α) (g : α → ℝ) : ℝ := (L.map g).sum

section Sums

variable {α : Type} (L M : List α) (g : α → ℝ)

theorem total_fin : total L g = ∑ i : Fin L.length, g (L.get i) := by
  induction L with
  | nil => simp [total]
  | cons x xs ih =>
    change total (x :: xs) g = ∑ i : Fin (xs.length+1), g ((x :: xs).get i)
    rw [Fin.sum_univ_succ]
    change g x + total xs g = g x + ∑ i : Fin xs.length, g (xs.get i)
    rw [ih]

theorem total_append : total (L ++ M) g = total L g + total M g := by
  simp [total]

theorem total_mono {f : α → ℝ} (h : ∀ x ∈ L, f x ≤ g x) :
    total L f ≤ total L g := List.sum_le_sum h

theorem total_sublist {L M : List α} (s : L.Sublist M) (h : ∀ x, 0 ≤ g x) :
    total L g ≤ total M g := by
  induction s with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact ih.trans (le_add_of_nonneg_left (h a))
  | cons₂ a _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact add_le_add le_rfl ih

end Sums

variable [DecidableEq I]

/-- Traverse both hypothetical continuations of every skip. When a
retained question repeats a known bit, its other branch is impossible.
The cutoff d counts original tests. The offset j counts prior skips. -/
def entries : ℕ → DT I → Plan I → List Bool → Face I → ℕ → List (Entry I)
  | 0, _, _, _, _, _ => []
  | _ + 1, .leaf _, _, _, _, _ => []
  | d + 1, .ask i l r, p, q, F, j =>
      match p q F i with
      | .keep =>
        match F i with
        | none =>
          entries d l p (q ++ [false]) (pin F i false) j ++
          entries d r p (q ++ [true]) (pin F i true) j
        | some false => entries d l p (q ++ [false]) F j
        | some true => entries d r p (q ++ [true]) F j
      | .skip bill =>
        (if bill then [⟨q,F,i,j⟩] else []) ++
          (entries d l p (q ++ [false]) F (j+1) ++ entries d r p (q ++ [true]) F (j+1))

def billed (D : ℕ) (t : DT I) (p : Plan I) := entries D t p [] blank 0

theorem entries_size (d : ℕ) (t : DT I) (p : Plan I) (q : List Bool) (F : Face I) (j : ℕ) :
    (entries d t p q F j).length < t.leaves := by
  have pos (u : DT I) : 0 < u.leaves := by
    induction u with
    | leaf => exact Nat.zero_lt_one
    | ask _ _ _ il _ => exact Nat.add_pos_left il _
  induction d generalizing t q F j with
  | zero => exact pos t
  | succ d ih =>
    cases t with
    | leaf => exact Nat.zero_lt_one
    | ask i l r =>
      have il := ih l (q ++ [false])
      have ir := ih r (q ++ [true])
      rw [entries,Tree.leaves]
      cases p q F i with
      | keep =>
        have hl := il (pin F i false) j
        have hr := ir (pin F i true) j
        have fl := il F j
        have fr := ir F j
        cases F i with
        | none => simp only [List.length_append]; omega
        | some b => cases b <;> simp only <;> omega
      | skip bill =>
        have hl := il F (j+1)
        have hr := ir F (j+1)
        cases bill <;> simp <;> omega

/-- Cap for a subtree of original depth d with j previous skips. -/
def cap (w : ℕ → ℝ) (j d : ℕ) : ℝ := ∑ k ∈ range d, 2^k * w (j+k)

theorem cap_step (w : ℕ → ℝ) (j d : ℕ) :
    cap w j (d+1) = w j + 2 * cap w (j+1) d := by
  rw [cap,cap,sum_range_succ',Finset.mul_sum,add_comm]
  simp only [Nat.add_zero,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show j + (k+1) = j+1+k by omega,pow_succ]
  ring

theorem cap_mono {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (j d : ℕ) :
    cap w j d ≤ cap w j (d+1) := by
  unfold cap
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw _))

omit [DecidableEq I] in
theorem cap_nonneg {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (j d : ℕ) :
    0 ≤ cap w j d :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (hw _)

/-- Contribution of a single occurrence to the specified input. -/
def onInput (x : Input I) (w : ℕ → ℝ) (e : Entry I) : ℝ :=
  if Fits e.face x then w e.prior else 0

theorem entries_bound (d : ℕ) (t : DT I) (p : Plan I) (q : List Bool) (F : Face I)
    (j : ℕ) (x : Input I) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    total (entries d t p q F j) (onInput x w) ≤ if Fits F x then cap w j d else 0 := by
  induction d generalizing t q F j with
  | zero => simp [entries,total,cap]
  | succ d ih =>
    cases t with
    | leaf =>
      simp only [entries,total,List.map_nil,List.sum_nil]
      split
      · exact cap_nonneg hw _ _
      exact le_rfl
    | ask i l r =>
      have il := ih l (q ++ [false])
      have ir := ih r (q ++ [true])
      rw [entries]
      cases p q F i with
      | keep =>
        have step : (if Fits F x then cap w j d else 0) ≤
            (if Fits F x then cap w j (d+1) else 0) := by
          split
          · exact cap_mono hw _ _
          exact le_rfl
        refine le_trans ?_ step
        cases e : F i with
        | some b =>
          cases b
          · exact il F j
          exact ir F j
        | none =>
          rw [total_append]
          refine (add_le_add (il _ _) (ir _ _)).trans ?_
          cases hx : x i <;> simp [fits_pin e,hx]
      | skip bill =>
        have here :
            total (if bill then [⟨q,F,i,j⟩] else []) (onInput x w) ≤
            if Fits F x then w j else 0 := by
          cases bill <;> by_cases a : Fits F x <;> simp [total,onInput,a,hw]
        rw [total_append,total_append]
        refine (add_le_add here (add_le_add (il _ _) (ir _ _))).trans ?_
        rw [cap_step]
        split <;> simp [two_mul]

/-- General pointwise bound for the list starting with no retained pins. -/
theorem input_bound (D : ℕ) (t : DT I) (p : Plan I) (x : Input I)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    total (billed D t p) (onInput x w) ≤ ∑ j ∈ range D, 2^j * w j := by
  have h : Fits blank x := by simp [Fits,blank]
  simpa only [billed,h,if_true,cap,Nat.zero_add] using
    entries_bound D t p [] blank 0 x w hw

/-- Number of possible billed skips after exactly j previous coin tosses. -/
def multiplicity (L : List (Entry I)) (x : Input I) (j : ℕ) : ℕ :=
  (univ.filter fun i : Fin L.length =>
    Fits (L.get i).face x ∧ (L.get i).prior = j).card

theorem multiplicity_le (D : ℕ) (t : DT I) (p : Plan I) (x : Input I) (j : ℕ) :
    multiplicity (billed D t p) x j ≤ 2^j := by
  have h := input_bound D t p x (fun k => if k = j then 1 else 0)
    (by intro k; by_cases h : k = j <;> simp [h])
  rw [total_fin] at h
  simp only [onInput,← ite_and,mul_ite, mul_one,mul_zero] at h
  rw [sum_ite_eq',sum_boole] at h
  have small : (multiplicity (billed D t p) x j : ℝ) ≤ 2^j := by
    refine h.trans ?_
    split
    · exact le_rfl
    positivity
  exact_mod_cast small

/-- The chance of surviving j independent promotions. -/
def weight (j : ℕ) : ℝ := (1/2 : ℝ)^j

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity

theorem weight_le_one (j : ℕ) : weight j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem weight_sq (j : ℕ) : weight j ^ 2 = (1/4 : ℝ)^j := by
  rw [weight,← pow_mul,mul_comm j, pow_mul]
  norm_num

theorem input_weight (D : ℕ) (t : DT I) (p : Plan I) (x : Input I) :
    total (billed D t p) (onInput x weight) ≤ D := by
  refine (input_bound D t p x weight weight_nonneg).trans ?_
  simp [weight,← mul_pow]

theorem input_quarter (D : ℕ) (t : DT I) (p : Plan I) (x : Input I) :
    total (billed D t p) (onInput x (fun j => (1/4 : ℝ)^j)) ≤ 2 := by
  refine (input_bound D t p x _ (fun j => by positivity)).trans ?_
  simp only [← mul_pow,show (2 : ℝ) * (1/4) = 1/2 by norm_num]
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← Finset.sum_mul,pow_zero]
    linarith only [ih]

/-- A linear loss for the preceding skips costs at most one unit
when weighted by the probability of surviving their promotions. -/
theorem linear_weight (j : ℕ) : weight j * (1 + j) ≤ 1 := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have pos := mul_nonneg (weight_nonneg j) (Nat.cast_nonneg (α := ℝ) j)
    rw [Nat.cast_succ,weight,pow_succ]
    unfold weight at ih pos
    linarith only [pos,ih]

/-- Finite arithmetic-geometric sum, with the exact missing tail. -/
theorem weighted_tail (D : ℕ) :
    (∑ j ∈ range D, weight j * (1 + j)) + 2 * (2 + D) * weight D = 4 := by
  induction D with
  | zero => norm_num [weight]
  | succ D ih =>
    unfold weight at *
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    linarith only [ih]

/-- Weighted pointwise estimate for penalties growing with the number
of deleted pins. The survival probability is squared before summing. -/
theorem input_square_linear (D : ℕ) (t : DT I) (p : Plan I) (x : Input I) :
    total (billed D t p) (onInput x (fun j => weight j ^ 2 * (1 + j))) ≤ 4 := by
  have h := input_bound D t p x (fun j => weight j ^ 2 * (1 + j))
    (fun j => mul_nonneg (sq_nonneg _) (by positivity))
  refine h.trans ?_
  have pair (j : ℕ) : (2 : ℝ)^j * weight j ^ 2 = weight j := by
    rw [weight_sq,← mul_pow]
    norm_num [weight]
  simp only [← mul_assoc,pair]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nonneg D))).trans_eq
    (weighted_tail D)

end Direct.Repetition.CoinPath
