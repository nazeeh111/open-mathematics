import CommonRounds
import DualBound
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-!
# Counting stable matchings of a profile with complementary ranks

At a rank threshold the chosen set of men is a union of cycles.
This program uses subsets of the men themselves. It does not need a
choice of cycle labels, a splitting lemma, or any restriction on parity.
-/

namespace IrvingLeather.LatinTransfer
open StableMarriage IrvingLeather.CommonRounds Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Ranks (n : ℕ) := Fin n → Fin n

def cut (v : Ranks n) (q : ℕ) : Mask n := univ.filter fun i => q ≤ (v i).val

@[simp] lemma cut_mem (v : Ranks n) (q : ℕ) (i : Fin n) :
    i ∈ cut v q ↔ q ≤ (v i).val := by simp [cut]

variable (A : ℕ → Mask n → Prop)

def valid (q : ℕ) (B : Mask n) : Finset (Ranks n) :=
  univ.filter fun v => (∀ i, (v i).val ≤ q) ∧ B ⊆ cut v q ∧
    (∀ t, 0 < t → t ≤ q → A t (cut v t))

lemma valid_mem (v : Ranks n) (q : ℕ) (B : Mask n) :
    v ∈ valid A q B ↔ (∀ i, (v i).val ≤ q) ∧ B ⊆ cut v q ∧
      (∀ t, 0 < t → t ≤ q → A t (cut v t)) := by
  simp only [valid,mem_filter,mem_univ,true_and]

def up (j : Fin n) (S : Mask n) (v : Ranks n) : Ranks n :=
  fun i => if i ∈ S then j else v i

def down (q : ℕ) (v : Ranks n) : Ranks n :=
  fun i => ⟨min q (v i).val, lt_of_le_of_lt (min_le_right _ _) (v i).isLt⟩

variable {q : ℕ} {j : Fin n} {B S : Mask n} {v : Ranks n}

lemma up_cut (eq : j.val = q+1) (h : v ∈ valid A q S) :
    cut (up j S v) (q+1) = S := by
  obtain ⟨l,_,_⟩ := (valid_mem A v q S).mp h
  ext i
  rw [cut_mem]
  by_cases hi : i ∈ S
  · simp [up,hi,eq]
  · simp [up,hi,show ¬q+1 ≤ (v i).val by have := l i; omega]

lemma up_valid (eq : j.val = q+1) (sub : B ⊆ S) (ha : A (q+1) S)
    (h : v ∈ valid A q S) : up j S v ∈ valid A (q+1) B := by
  obtain ⟨l,b,g⟩ := (valid_mem A v q S).mp h
  rw [valid_mem,up_cut A eq h]
  refine ⟨fun i => ?_,sub,fun t ht le => ?_⟩
  · have := l i
    unfold up
    split <;> omega
  rcases le.eq_or_lt with rfl|lt
  · rwa [up_cut A eq h]
  have e : cut (up j S v) t = cut v t := by
    ext i
    rw [cut_mem,cut_mem]
    by_cases hi : i ∈ S
    · have z := (cut_mem v q i).mp (b hi)
      simp only [up,if_pos hi]
      omega
    · simp [up,hi]
  rw [e]
  exact g t ht (by omega)

lemma down_valid (h : v ∈ valid A (q+1) B) :
    down q v ∈ valid A q (cut v (q+1)) := by
  obtain ⟨_,_,g⟩ := (valid_mem A v _ _).mp h
  rw [valid_mem]
  refine ⟨fun i => min_le_left _ _,?_,fun t ht le => ?_⟩
  · intro i hi
    rw [cut_mem] at hi ⊢
    simp only [down]
    omega
  have e : cut (down q v) t = cut v t := by
    ext i
    simp only [cut_mem,down]
    omega
  rw [e]
  exact g t ht (by omega)

lemma down_up (eq : j.val = q+1) (h : v ∈ valid A q S) :
    down q (up j S v) = v := by
  obtain ⟨l,b,_⟩ := (valid_mem A v q S).mp h
  funext i
  apply Fin.ext
  have z := l i
  by_cases hi : i ∈ S
  · have := (cut_mem v q i).mp (b hi)
    simp only [down,up,if_pos hi]
    omega
  · simp [down,up,hi,min_eq_right z]

lemma up_down (eq : j.val = q+1) (h : v ∈ valid A (q+1) B) :
    up j (cut v (q+1)) (down q v) = v := by
  obtain ⟨l,_,_⟩ := (valid_mem A v _ _).mp h
  funext i
  apply Fin.ext
  have := l i
  simp only [up,cut_mem,down]
  split
  · omega
  · change min q (v i).val = (v i).val
    omega

def choices (q : ℕ) (B : Mask n) : Finset (Mask n) :=
  univ.filter fun S => B ⊆ S ∧ A q S

theorem partition (eq : j.val = q+1) (T : Mask n) :
    valid A (q+1) T = (choices A (q+1) T).biUnion
      fun U => (valid A q U).image (up j U) := by
  ext r
  rw [mem_biUnion]
  constructor
  · intro hr
    obtain ⟨_,sub,g⟩ := (valid_mem A r _ _).mp hr
    refine ⟨cut r (q+1),mem_filter.mpr ⟨mem_univ _,sub,g _ (by omega) le_rfl⟩,
      mem_image.mpr ⟨down q r,down_valid A hr,up_down A eq hr⟩⟩
  · rintro ⟨U,hU,hu⟩
    obtain ⟨_,sub,ha⟩ := mem_filter.mp hU
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact up_valid A eq sub ha hr

theorem count_succ (hq : q+1 < n) (T : Mask n) :
    #(valid A (q+1) T) = ∑ U ∈ choices A (q+1) T, #(valid A q U) := by
  let k : Fin n := ⟨q+1,hq⟩
  have eq : k.val = q+1 := rfl
  rw [partition A eq T,card_biUnion]
  · apply sum_congr rfl
    intro U _
    apply card_image_of_injOn
    intro x hx y hy e
    exact (down_up A eq hx).symm.trans ((congrArg (down q) e).trans (down_up A eq hy))
  · intro U _ V _ hn
    apply disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,hb,e⟩ := mem_image.mp h₂
    apply hn
    rw [← up_cut A eq ha,← e,up_cut A eq hb]

theorem count_zero (T : Mask n) : #(valid A 0 T) = 1 := by
  let z : Ranks n := fun i => ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  rw [card_eq_one]
  refine ⟨z,?_⟩
  ext v
  rw [valid_mem,mem_singleton]
  constructor
  · intro h
    funext i
    exact Fin.ext (Nat.eq_zero_of_le_zero (h.1 i))
  · rintro rfl
    exact ⟨fun _ => le_rfl,fun i _ => (cut_mem _ _ _).mpr (by omega),fun t a b => by omega⟩

def matrix (q : ℕ) : DualBound.Arc Unit (Mask n) where
  left := ()
  right := ()
  matrix := fun i j => if j ∈ choices A q i then 1 else 0

def values : ℕ → DualBound.Row (Mask n)
  | 0 => fun _ => 1
  | q+1 => DualBound.push (matrix A (q+1)) (values q)

theorem count_valid (t : ℕ) (ht : t < n) (T : Mask n) :
    #(valid A t T) = values A t T := by
  induction t generalizing T with
  | zero => exact count_zero A T
  | succ t ih =>
    rw [count_succ A ht,values]
    simp only [DualBound.push,matrix,ite_mul,one_mul,zero_mul]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl (fun i _ => ih (by omega) i)

variable (p : Profile n) (hc : complementary p)

def permitted (t : ℕ) (T : Mask n) : Prop :=
  ∀ a b : Fin n, a.val+1 = b.val → b.val = t → ∀ w,
    ((roundPerm p hc a).symm w ∈ T ↔ (roundPerm p hc b).symm w ∈ T)

theorem valid_closed (r : Ranks n) :
    r ∈ valid (permitted p hc) (n-1) ∅ ↔ closed p hc r := by
  rw [valid_mem]
  constructor
  · intro h a b e w
    have g := h.2.2 b.val (by omega) (by omega) a b e rfl w
    simp only [cut_mem] at g
    exact g
  · intro h
    refine ⟨fun i => by have := (r i).isLt; omega, empty_subset _,?_⟩
    intro t _ _ a b e f w
    subst t
    simp only [cut_mem]
    exact h a b e w

theorem latin_count (hn : 0 < n) :
    numStableMatchings p = values (permitted p hc) (n-1) ∅ := by
  rw [common_count p hc, ← count_valid _ _ (by omega)]
  have eq : valid (permitted p hc) (n-1) ∅ =
      univ.filter (fun r : Ranks n => closed p hc r) := by
    ext r
    rw [valid_closed p hc]
    simp
  rw [eq]
  exact Fintype.card_subtype _

open IrvingLeather.DualBound

/-- The list starts just after threshold i. The one-state alphabet here
keeps the unsplit masks of the men throughout. -/
def decisions : ℕ → ℕ → List (Layer Unit (Mask n))
  | 0, _ => []
  | k+1, i => {matrix A (i+1)} :: decisions k (i+1)

theorem reach (c : ℕ) (G : Scores Unit (Mask n)) (k i : ℕ) :
    attainable c G (decisions A k i) () (values A i) ↔
      ∃ w ∈ G (), c ≤ dot w (values A (i+k)) := by
  induction k generalizing i with
  | zero => simp only [decisions,attainable,Nat.add_zero]
  | succ k ih =>
    rw [decisions,attainable]
    simp only [mem_singleton,exists_eq_left]
    rw [show i + k.succ = i+1+k by omega]
    refine (and_iff_right ?_).trans ?_
    · trivial
    · exact ih (i+1)

def lastScore (_ : Unit) : Finset (Row (Mask n)) :=
  {fun b => if b = ∅ then 1 else 0}

theorem latin_test (hn : 0 < n) (c : ℕ) :
    c ≤ numStableMatchings p ↔
    (forms c lastScore (decisions (permitted p hc) (n-1) 0) (fun _ _ => 1) ()).Nonempty := by
  rw [latin_count p hc hn, ← exact_start]
  have h := reach (permitted p hc) c lastScore (n-1) 0
  rw [Nat.zero_add] at h
  change _ ↔ attainable _ _ _ () (values (permitted p hc) 0)
  rw [h]
  simp [dot,lastScore]

#print axioms count_succ
#print axioms latin_count
#print axioms latin_test

end
end IrvingLeather.LatinTransfer
