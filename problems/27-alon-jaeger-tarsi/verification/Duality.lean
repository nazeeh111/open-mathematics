import Truncation

/-!
# A top coefficient for a rectangular relation matrix implies
a nonzero product in the ring truncated at fifth powers

The row matrix of the relations is [-A | I]. This proof works with
any number of rows of A, including one more than the number of columns.
The field may be any field of characteristic five.
-/

noncomputable section
namespace AJT.WangYang
open MvPolynomial Finset
attribute [local instance] primeFive

variable {I J K : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def copies (B : I → J → K) (i : I) (j : J × Fin 3) : K := B i j.1

omit [DecidableEq I] [DecidableEq J] in
lemma split_rows (B : I → J → K) :
    aeval splitVar (rows B (fours I)) = rows (copies B) (fours I) := by
  simp only [rows, map_prod, map_pow, lin, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq, splitVar, Finset.mul_sum, copies, Fintype.sum_prod_type]

/-- All row powers times the product of the variables survive truncation. -/
theorem ambient [CharP K 5] (B : I → J → K) (s : Finset (J × Fin 3))
    (nz : coeff (fours I) (∏ j ∈ s, lin (fun i => copies B i j)) ≠ 0) :
    ¬ Killed 5 ((∏ j, X j) * rows B (fours I)) := by
  intro h
  have z := (killed_drop _ h).map (l:=2) (splitVar (K:=K)) (fun j => killed_split j)
  rw [split_rows] at z
  specialize z (bits s) (fun j => by rw [bits_at]; split <;> decide)
  rw [transpose] at z
  apply nz
  refine (mul_eq_zero.mp z).resolve_left ?_
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [fours_apply,Ne,CharP.cast_eq_zero_iff K 5]
  decide

/-- The independent relations between the input and the output. -/
def graph (A : I → J → K) (i : I) : J ⊕ I → K :=
  Sum.elim (fun j => -A i j) (fun j => if j=i then 1 else 0)

def left (j : J) : MvPolynomial (J ⊕ I) K := X (.inl j)

omit [DecidableEq J] in
lemma relation (A : I → J → K) (i : I) :
    X (.inr i : J ⊕ I) - aeval (left (I:=I) (K:=K)) (lin (A i)) = lin (graph A i) := by
  simp only [lin, Fintype.sum_sum_type, graph, Sum.elim_inl, Sum.elim_inr,
    map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, left, map_neg, neg_mul,
    Finset.sum_neg_distrib]
  simp [ite_mul, sub_eq_add_neg, add_comm]

omit [DecidableEq I] [DecidableEq J] in
private lemma takes_fifth [CharP K 5] (B : I → J → K) (i : I) :
    Killed 5 (lin (B i) * rows B (fours I)) := by
  classical
  unfold rows
  rw [← mul_prod_erase _ _ (mem_univ i), fours_apply, ← mul_assoc,
    ← pow_succ']
  exact (killed_linear _).mul _

omit [DecidableEq J] in
lemma restrict_graph [CharP K 5] (A : I → J → K) (s : Finset I) :
    Killed 5 (((∏ i ∈ s, X (.inr i : J ⊕ I)) -
       ∏ i ∈ s, aeval (left (I:=I) (K:=K)) (lin (A i))) * rows (graph A) (fours I)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, sub_self, zero_mul]
    exact fun _ _ => coeff_zero _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have extra := takes_fifth (graph A) i
    rw [← relation] at extra
    have eq (x y z t r : MvPolynomial (J ⊕ I) K) :
        (x*z-y*t)*r = ((x-y)*r)*z + ((z-t)*r)*y := by ring
    rw [eq]
    exact (extra.mul _).add (ih.mul _)

omit [DecidableEq J] [DecidableEq I] in
private lemma left_map (A : I → J → K)
    (h : Killed 5 ((∏ j, X j) * ∏ i, lin (A i))) :
    Killed 5 ((∏ j : J, X (.inl j : J ⊕ I)) *
      ∏ i, aeval (left (I:=I) (K:=K)) (lin (A i))) := by
  have hx : ∀ j : J, Killed 5 ((left (K:=K) (I:=I) j)^5) :=
    fun j => killed_pow (Sum.inl j : J ⊕ I) 5
  have hz := Killed.map h (left (I:=I) (K:=K)) hx
  rw [map_mul, map_prod, map_prod] at hz
  simp only [aeval_X] at hz
  exact hz

omit [Fintype I] [DecidableEq I] in
private lemma combine (x y z r : MvPolynomial I K)
    (d : Killed 5 ((y-z)*r)) (h : Killed 5 (x*z)) :
    Killed 5 ((x*y)*r) := by
  rw [show (x*y)*r = ((y-z)*r)*x + (x*z)*r by ring]
  exact (d.mul x).add (h.mul r)

omit [DecidableEq J] in
lemma product_map [CharP K 5] (A : I → J → K)
    (h : Killed 5 ((∏ j, X j) * ∏ i, lin (A i))) :
    Killed 5 ((∏ j : J ⊕ I, X j) * rows (graph A) (fours I)) := by
  rw [Fintype.prod_sum_type]
  exact combine (∏ j : J, X (.inl j : J ⊕ I)) (∏ i : I, X (.inr i : J ⊕ I))
    (∏ i, aeval (left (I:=I) (K:=K)) (lin (A i))) (rows (graph A) (fours I))
    (restrict_graph A univ) (left_map A h)

/-- Verification of a supplied column product for a basis and an
arbitrary further list. No rank or nonsingularity test is needed. -/
theorem graded [CharP K 5] (A : I → J → K) (s : Finset ((J ⊕ I) × Fin 3))
    (nz : coeff (fours I) (∏ j ∈ s, lin (fun i => copies (graph A) i j)) ≠ 0) :
    ¬ Killed 5 ((∏ j, X j) * ∏ i, lin (A i)) :=
  fun h => ambient (graph A) s nz (product_map A h)

#print axioms ambient
#print axioms graded
end AJT.WangYang
end
