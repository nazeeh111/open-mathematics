import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Transfer across a full layer of events

The newest layer comes first in a trace. For an occupied set T of new
vertices, f T denotes the old vertices forced by T. This version permits
an arbitrary finite width and arbitrary demand maps. On an incidence graph
f is union of the immediate predecessor sets. The oldest layer forces
the empty set in the empty history.
-/
namespace IrvingLeather.Rounds
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000

variable {m : ℕ}

abbrev Mask (m : ℕ) := Finset (Fin m)
abbrev Demand (m : ℕ) := Mask m → Mask m

def supersets (b : Mask m) := univ.filter (fun t : Mask m => b ⊆ t)

/-- Trace of an ideal with the required vertices at the newest layer. -/
def traces : List (Demand m) → Mask m → Finset (List (Mask m))
  | [], b => if b = ∅ then {[]} else ∅
  | f :: fs, b =>
    (supersets b).biUnion fun t => (traces fs (f t)).image (List.cons t)

/-- An occupied vertex contributes exactly when the layer above it
does not force it. Required vertices on the newest layer are excluded. -/
def degree : List (Demand m) → Mask m → List (Mask m) → ℕ
  | f :: fs, b, t :: ts => (t \ b).card + degree fs (f t) ts
  | _, _, _ => 0

def weight (fs : List (Demand m)) (x : ℝ) (b : Mask m) :=
  ∑ a ∈ traces fs b, x ^ degree fs b a

def transfer (f : Demand m) (x : ℝ) (v : Mask m → ℝ) (b : Mask m) :=
  ∑ t ∈ supersets b, x ^ (t \ b).card * v (f t)

lemma decode (f : Demand m) (fs : List (Demand m)) (b t : Mask m) (a : List (Mask m)) :
    t :: a ∈ traces (f :: fs) b ↔ b ⊆ t ∧ a ∈ traces fs (f t) := by
  rw [traces]
  simp only [mem_biUnion, mem_image, supersets, mem_filter, mem_univ, true_and,
    List.cons.injEq]
  constructor
  · rintro ⟨_, hb, _, ha, rfl, rfl⟩
    exact ⟨hb,ha⟩
  · rintro ⟨hb, ha⟩
    exact ⟨t,hb,a,ha,rfl,rfl⟩

theorem step (f : Demand m) (fs : List (Demand m)) (x : ℝ) (b : Mask m) :
    weight (f :: fs) x b = transfer f x (weight fs x) b := by
  unfold weight transfer
  rw [traces, sum_biUnion]
  · refine sum_congr rfl ?_
    intro t _
    rw [sum_image, mul_sum]
    · refine sum_congr rfl ?_
      intro a _
      rw [degree, pow_add]
    · intro u _ v _ h
      exact (List.cons.inj h).2
  · intro t _ u _ h
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,he⟩ := mem_image.mp hb
    exact h (List.cons.inj he).1.symm

theorem count (fs : List (Demand m)) (b : Mask m) :
    weight fs 1 b = (traces fs b).card := by
  simp [weight]

theorem monotone_step (f : Demand m) (x : ℝ) (hx : 0 ≤ x)
    {u v : Mask m → ℝ} (le : ∀ t, u t ≤ v t) (b : Mask m) :
    transfer f x u b ≤ transfer f x v b := by
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le _) (pow_nonneg hx _)

/-- Equality at the empty requirement propagates to the preceding layer. -/
theorem tight (f : Demand m) (hf : f ∅ = ∅)
    {u v : Mask m → ℝ} (le : ∀ t, u t ≤ v t)
    (eq : transfer f 1 u ∅ = transfer f 1 v ∅) : u ∅ = v ∅ := by
  simp only [transfer, one_pow, one_mul] at eq
  have he : (∅ : Mask m) ∈ supersets ∅ := by simp [supersets]
  have take (t : Mask m) (_ : t ∈ supersets ∅) : u (f t) ≤ v (f t) := le _
  simpa only [hf] using (sum_eq_sum_iff_of_le take).mp eq ∅ he

section ClosedRun

/-- Encode the L+1 positions in a closed run by 0 through L. An
additional internal change before or after the run contributes a new
visit, with extra indices L+1 and L+2. -/
def visits (L : ℕ) (c d : Mask m) (i : Fin m) : Finset ℕ :=
  range (L+1) ∪ (if i ∈ c then {L+1} else ∅) ∪ (if i ∈ d then {L+2} else ∅)

lemma visits_count (L : ℕ) (c d : Mask m) (i : Fin m) :
    (visits L c d i).card =
      L+1+(if i ∈ c then 1 else 0)+(if i ∈ d then 1 else 0) := by
  by_cases hc : i ∈ c <;> by_cases hd : i ∈ d <;>
    simp [visits, hc, hd]

theorem run_capacity (L c₀ d₀ : ℕ) (c d : Mask m)
    (hc : c.card = 2*c₀) (hd : d.card = 2*d₀)
    (partner : Fin m → ℕ → Fin m)
    (fresh : ∀ i, Set.InjOn (partner i) (visits L c d i : Set ℕ)) :
    m*(L+1)+2*c₀+2*d₀ ≤ m*m := by
  have le (i : Fin m) (_ : i ∈ univ) : (visits L c d i).card ≤ m := by
    rw [← card_image_of_injOn (fresh i)]
    simpa using card_le_univ ((visits L c d i).image (partner i))
  have h := sum_le_sum le
  simp only [visits_count,sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← card_filter] at h
  have f (s : Mask m) : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [f c,f d,hc,hd] at h
  simpa only [Nat.mul_add] using h

theorem exclusions (r L c d : ℕ) (hr : 1 ≤ r)
    (cap : 2*r*(L+1)+2*c+2*d ≤ 2*r*(2*r)) :
    L ≤ 2*r-1 ∧ (L = 2*r-1 → c+d = 0) ∧ (L = 2*r-2 → c+d ≤ r) := by
  have bound : L+1 ≤ 2*r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*r by omega)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    rw [show L+1 = 2*r by omega] at cap
    omega
  · intro h
    have he : 2*r*(L+1)+2*r=2*r*(2*r) := by
      rw [← Nat.mul_succ, show (L+1).succ = 2*r by omega]
    omega
end ClosedRun

def b₂ (x : ℝ) := 3*(1+x)^2-2
def b₃ (x : ℝ) := 3*(b₂ x)^2-2*(1+x)^4
def b₄ (x : ℝ) := 3*(b₃ x)^2-2*(b₂ x)^4

theorem shift (y : ℝ) :
    b₄ (1+y) = 195472 + 958848*y + 2001120*y^2 + 2316864*y^3 +
       1625736*y^4 + 707808*y^5 + 186888*y^6 + 27408*y^7 + 1713*y^8 := by
  unfold b₄ b₃ b₂
  ring

#print axioms decode
#print axioms step
#print axioms count
#print axioms monotone_step
#print axioms tight
#print axioms visits_count
#print axioms run_capacity
#print axioms exclusions
#print axioms shift
end
end IrvingLeather.Rounds
