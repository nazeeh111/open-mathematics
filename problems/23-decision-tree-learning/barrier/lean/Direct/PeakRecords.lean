import Direct.PeakForecast

/-! Lost weight in an ordered sequence of address forecasts with a delayed transcript. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Records

/-- A vertex has a position, one more than its depth. Only earlier
directions matter. An arbitrary completion beyond the position is harmless. -/
structure Vertex where
  pos : ℕ
  dir : ℕ → Bool

def hasSuffix (y : ℕ → Bool) (H j : ℕ) (x : Vertex) :=
  j ≤ x.pos ∧ ∀ i, i < j → j ≤ i+H → x.dir i = y i

def outside (y : ℕ → Bool) (i : ℕ) (x : Vertex) :=
  x.pos ≤ i ∨ x.dir i ≠ y i

def cone (b : Bool) (i : ℕ) (x : Vertex) :=
  i < x.pos ∧ x.dir i = b

variable {H i j k : ℕ} {y : ℕ → Bool}

theorem near {x : Vertex} (m : hasSuffix y H j x)
    (l : i < j) (h : j ≤ i+H) (lost : outside y i x) : False := by
  rcases lost with p|p
  · have := m.1
    omega
  exact p (m.2 i l h)

def mass (w : Vertex → ℕ) (S : Finset Vertex) := ∑ x ∈ S, w x

def predict (w : Vertex → ℕ) (S : Finset Vertex) (i : ℕ) : Bool :=
  decide (mass w (S.filter (cone false i)) ≤ mass w (S.filter (cone true i)))

def loss (y : ℕ → Bool) (S : Finset Vertex) (i : ℕ) :=
  S.filter (outside y i)

theorem half (w : Vertex → ℕ) (S : Finset Vertex)
    (miss : predict w S i ≠ y i) (big : k ≤ mass w S) :
    k ≤ 2 * mass w (loss y S i) := by
  have e : ∀ b, mass w (S.filter (cone b i)) + mass w (S.filter fun x => ¬ cone b i x) =
      mass w S := fun b => sum_filter_add_sum_filter_not S (cone b i) w
  have de : loss y S i = S.filter fun x => ¬ cone (y i) i x := by
    ext x
    simp only [loss,mem_filter,cone,outside,not_and_or,not_lt,ne_eq]
  have opp (b : Bool) :
      mass w (S.filter (cone (!b) i)) ≤ mass w (S.filter fun x => ¬ cone b i x) := by
    unfold mass
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    obtain ⟨m,_,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,fun r => by have hh := r.2; rw [v] at hh; cases b <;> contradiction⟩
  rw [de]
  have sum := e (y i)
  have inc := opp (y i)
  unfold predict at miss
  cases b : y i <;> simp only [b,Bool.not_false,Bool.not_true,ne_eq,decide_eq_true_eq,
    decide_eq_false_iff_not,not_not] at miss sum inc ⊢ <;> omega

/-- Far intersections force an exact suffix match for a vertex already recorded. -/
def separated (y : ℕ → Bool) (H : ℕ) (R : ℕ → Finset Vertex) (A : Finset ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i+H < j → ∀ x ∈ R i, ¬ hasSuffix y H j x

variable {A : Finset ℕ} {R : ℕ → Finset Vertex}

theorem separate (root : ∀ i ∈ A, ∀ x ∈ R i, hasSuffix y H i x)
    (far : separated y H R A) :
    (A : Set ℕ).PairwiseDisjoint (fun i => loss y (R i) i) := by
  have step (i : ℕ) (a : i ∈ A) (j : ℕ) (b : j ∈ A) (l : i < j) :
      Disjoint (loss y (R i) i) (loss y (R j) j) := by
    apply disjoint_left.mpr
    intro x u v
    have m := root j b x (mem_filter.mp v).1
    by_cases close : j ≤ i+H
    · exact near m l close (mem_filter.mp u).2
    exact far i a j b (by omega) x (mem_filter.mp u).1 m
  intro i a j b ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact step i a j b l
  exact (step _ b _ a l).symm

/-- Distinct lost vertices, including a record consisting of one checkpoint. -/
theorem union_size (u : ℕ → Vertex → ℕ) (w : Vertex → ℕ)
    (root : ∀ i ∈ A, ∀ x ∈ R i, hasSuffix y H i x)
    (far : separated y H R A)
    (miss : ∀ i ∈ A, predict (u i) (R i) i ≠ y i)
    (big : ∀ i ∈ A, k ≤ mass (u i) (R i))
    (tag : ∀ i ∈ A, ∀ x ∈ loss y (R i) i, w x = u i x) :
    A.card*k ≤ 2*mass w (A.biUnion fun i => loss y (R i) i) := by
  unfold mass
  rw [sum_biUnion (separate root far),mul_sum]
  have h := sum_le_sum (s := A) (fun i hi => half (u i) (R i) (miss i hi) (big i hi))
  rw [sum_congr rfl (show ∀ i ∈ A, 2*(∑ x ∈ loss y (R i) i, w x) =
      2*(∑ x ∈ loss y (R i) i, u i x) from fun i hi => congrArg (2*·) (sum_congr rfl (tag i hi)))]
  simpa only [mass,sum_const,nsmul_eq_mul] using h

/-- Repeated or overlapping assignments can be discarded. Remaining
flagged occurrences give distinct pins in the original input. -/
theorem pins {I J : Type} (map : J → I) (S F E : Finset J) (P : Finset I)
    (a b : ℕ) (flags : a*S.card ≤ 2*b*F.card) (collisions : 4*b*E.card ≤ a*S.card)
    (inj : Set.InjOn map (↑(F \ E))) (paid : ∀ x ∈ F \ E, map x ∈ P) :
    a*S.card ≤ 4*b*P.card := by
  have h : (F \ E).card ≤ P.card := card_le_card_of_injOn map paid inj
  have d : F.card ≤ P.card + E.card := by
    have u : F ⊆ F \ E ∪ E := by
      intro x m
      by_cases e : x ∈ E
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,e⟩)
    have q := (card_le_card u).trans (card_union_le _ _)
    omega
  linarith only [flags,collisions,Nat.mul_le_mul_left b d]

end Records

end Direct.Peak
