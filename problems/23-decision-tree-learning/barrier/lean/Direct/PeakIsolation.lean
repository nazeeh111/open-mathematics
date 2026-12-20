import Direct.BandFactors
import Direct.PeakCompile

/-! Isolation of a single label over an arbitrary field. The data supports can overlap away from the selected coefficient. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Peak
open Direct.Band
set_option maxHeartbeats 1600000

namespace Isolation
variable {I J K : Type} [Field K] [DecidableEq I]

omit [DecidableEq I] in
theorem coefficient_sum (A : Finset J) (b : J → Map I K) (S : Finset I) :
    cf (fun X => ∑ j ∈ A, b j X) S = ∑ j ∈ A, cf (b j) S := by
  simp only [cf,mul_sum]
  rw [sum_comm]

def table (z : Map I K) (A : Finset J) (f g : J → Map I K) : Map I K :=
  fun X => z X + ∑ j ∈ A, f j X * g j X

variable {A : Finset J} {z : Map I K} {f g : J → Map I K} {S T U V : Finset I}

/-- A polynomial using only coordinates in U sets its coefficient on S
to zero unless S is contained in U. -/
theorem within {a : Map I K} (h : OnSet a U) (b : cf a S ≠ 0) : S ⊆ U := by
  intro i m
  exact Classical.byContradiction fun e => b (h.missing e m)

/-- The coefficient map on disjoint coordinate sets is a tensor product. -/
theorem divided {a b : Map I K} (p : OnSet a U) (q : OnSet b V) (d : Disjoint U V)
    (m : S ⊆ U ∪ V) :
    cf (fun X => a X*b X) S = cf a (S ∩ U) * cf b (S ∩ V) ∧
    S.card = (S ∩ U).card + (S ∩ V).card := by
  have e : (S ∩ U) ∪ (S ∩ V) = S := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr m]
  have l : S ∩ U ⊆ U := inter_subset_right
  have r : S ∩ V ⊆ V := inter_subset_right
  have v := pair_product p q l r d
  have u := card_union_of_disjoint (d.mono l r)
  rw [e] at v u
  exact ⟨v,u⟩

theorem product_bound {a b : Map I K} {m n : ℕ} (p : OnSet a U) (q : OnSet b V)
    (d : Disjoint U V) (am : Below (m+1) a) (bn : Below (n+1) b) :
    Below (m+n+1) (fun X => a X*b X) := by
  intro S size
  by_contra ne
  have l : OnSet (fun X => a X*b X) (U ∪ V) := by
    intro X Y eq
    change a X * b X = a Y * b Y
    rw [p X Y (fun i hi => eq i (mem_union_left _ hi)),
        q X Y (fun i hi => eq i (mem_union_right _ hi))]
  obtain ⟨e,c⟩ := divided p q d (within l ne)
  by_cases high : m+1 ≤ (S ∩ U).card
  · exact ne (by rw [e,am _ high,zero_mul])
  exact ne (by rw [e,bn _ (by omega),mul_zero])

/-- Many labels share the same variables. The label with a unique
data support retains the whole coefficient of its selector. -/
theorem isolate (f_on : ∀ j ∈ A, OnSet (f j) U) (g_on : ∀ j ∈ A, OnSet (g j) V)
    (d : Disjoint U V) (s : S ⊆ U) (t : T ⊆ V) (b : cf z (S ∪ T) = 0)
    {j : J} (m : j ∈ A) (a : cf (f j) S ≠ 0) (c : cf (g j) T ≠ 0)
    (distinct : ∀ i ∈ A, i ≠ j → cf (g i) T = 0) :
    cf (table z A f g) (S ∪ T) ≠ 0 ∧ (S ∪ T).card = S.card + T.card := by
  refine ⟨?_,card_union_of_disjoint (d.mono s t)⟩
  unfold table
  rw [cf_add,b,zero_add,coefficient_sum,sum_eq_single_of_mem j m]
  · rw [pair_product (f_on j m) (g_on j m) s t d]
    exact mul_ne_zero a c
  intro i hi ne
  rw [pair_product (f_on i hi) (g_on i hi) s t d,distinct i hi ne,mul_zero]

omit [DecidableEq I] in
/-- An individually admissible test has a contributing summand large
enough to explain it, provided the baseline cannot explain it. -/
theorem origin {i : I} {u : ℕ → ℕ}
    (test : permits u (table z A f g) i)
    (small : ∀ S, cf z S ≠ 0 → ∃ T, cf (table z A f g) T ≠ 0 ∧ u S.card < T.card) :
    ∃ j ∈ A, ∃ S : Finset I, i ∈ S ∧ cf (fun X => f j X*g j X) S ≠ 0 ∧
      ∀ T, cf (table z A f g) T ≠ 0 → T.card ≤ u S.card := by
  obtain ⟨S,m,ne,b⟩ := test
  have zz : cf z S = 0 := by
    by_contra n
    obtain ⟨T,nz,gt⟩ := small S n
    exact (not_le.mpr gt) (b T nz)
  unfold table at ne
  rw [cf_add,zz,zero_add,coefficient_sum] at ne
  obtain ⟨j,jm,jn⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ⟨j,jm,S,m,jn,b⟩

theorem blocked {u : ℕ → ℕ} {m : ℕ} (mono : Monotone u)
    (f_on : ∀ j ∈ A, OnSet (f j) U) (g_on : ∀ j ∈ A, OnSet (g j) V)
    (d : Disjoint U V) (s : S ⊆ U) (t : T ⊆ V) (b : cf z (S ∪ T) = 0)
    {j : J} (jm : j ∈ A) (a : cf (f j) S ≠ 0) (c : cf (g j) T ≠ 0)
    (distinct : ∀ i ∈ A, i ≠ j → cf (g i) T = 0)
    {i : I} (low : ∀ W, i ∈ W → cf (table z A f g) W ≠ 0 → W.card ≤ m)
    (gap : u m < S.card + T.card) : ¬ permits u (table z A f g) i := by
  obtain ⟨live,count⟩ := isolate f_on g_on d s t b jm a c distinct
  rintro ⟨W,x,n,h⟩
  exact (not_le.mpr gap) (count.ge.trans ((h _ live).trans (mono (low W x n))))

end Isolation

end Direct.Peak
