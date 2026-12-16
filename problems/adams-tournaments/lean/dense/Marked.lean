import PathBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The finite optimization in terms of paths in a two-vertex deletion.
Paths, cycles and the reversed relation are the objects from PathBridge.
No enumeration or upper bound on the order is assumed.
-/
open OMA.S_opg_adams_conjecture OMA.AdamBridge Finset
open scoped Classical
namespace Adam.Marked
noncomputable section
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
variable (T : V n → V n → Prop) (x y : V n)

/-- Nonempty simple words retained in the deletion of x and y. -/
def interior : Finset (List (V n)) :=
  (List.finite_length_le (Fin n) n).toFinset.filter
    fun l => l ≠ [] ∧ l.Nodup ∧ l.IsChain T ∧ x ∉ l ∧ y ∉ l

theorem in_interior (l : List (V n)) :
    l ∈ interior T x y ↔ l ≠ [] ∧ l.Nodup ∧ l.IsChain T ∧ x ∉ l ∧ y ∉ l := by
  rw [interior, mem_filter, Set.Finite.mem_toFinset]
  refine and_iff_right_of_imp ?_
  intro h
  simpa using h.2.1.length_le_card

theorem symmetric : interior T x y = interior T y x := by
  ext l
  simp only [in_interior]
  tauto

def bit (p : Prop) : ℤ := if p then 1 else 0

private theorem ends (l : List (V n)) (h : l ≠ []) (c : V n) :
    l.head? = some (l.headD c) ∧ l.getLast? = some (l.getLastD c) := by
  constructor
  · cases l with
    | nil => contradiction
    | cons => rfl
  · obtain ⟨v,hv⟩ : ∃ v, l.getLast? = some v := by
      cases hv : l.getLast? with
      | none => simp_all
      | some v => exact ⟨v, rfl⟩
    simp [hv]

theorem marked_criterion (c : V n) (hxy : x ≠ y) (l : List (V n)) (hl : l ≠ []) :
    x :: (l ++ [y]) ∈ pathSet T x y ↔
      l ∈ interior T x y ∧ T x (l.headD c) ∧ T (l.getLastD c) y := by
  obtain ⟨i, hi⟩ : ∃ i, l.head? = some i := ⟨_, (ends l hl c).1⟩
  obtain ⟨j, hj⟩ : ∃ j, l.getLast? = some j := ⟨_, (ends l hl c).2⟩
  simp [mem_pathSet_iff, in_interior, hl, List.nodup_cons, List.nodup_append,
    List.isChain_cons, List.isChain_append, List.head?_append,
    hi, hj, hxy]
  grind

theorem interior_count (c : V n) (hxy : x ≠ y) :
    ((pathSet T x y \ {[x,y]}).ncard : ℤ) =
      ∑ l ∈ interior T x y, bit (T x (l.headD c)) * bit (T (l.getLastD c) y) := by
  let R := fun l : List (V n) => T x (l.headD c) ∧ T (l.getLastD c) y
  let D := (interior T x y).filter R
  let f := fun l : List (V n) => x :: (l ++ [y])
  have hi : Function.Injective f := by
    intro a b he
    simpa [f] using he
  have eq : pathSet T x y \ {[x,y]} = f '' (D : Set (List (V n))) := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      obtain ⟨l, rfl⟩ := exists_eq_cons_of_head? hz.2.2.1
      have hn' : l ≠ [] := by
        rintro rfl
        have hh := hz.2.2.2
        exact hxy (by simpa using hh)
      have hl : l.getLast? = some y := by
        have hh := hz.2.2.2
        cases l with
        | nil => contradiction
        | cons => exact hh
      obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have ha : a ≠ [] := by rintro rfl; exact hn rfl
      exact ⟨a, mem_filter.2 ((marked_criterion T x y c hxy a ha).1 hz), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hh := mem_filter.1 (show a ∈ D from ha)
      have hn := ((in_interior T x y a).1 hh.1).1
      refine ⟨(marked_criterion T x y c hxy a hn).2 hh, ?_⟩
      intro he
      have h' : a ++ [y] = [] ++ [y] := List.cons.inj (show f a = [x,y] from he) |>.2
      exact hn (List.append_cancel_right h')
  rw [eq, Set.InjOn.ncard_image hi.injOn, Set.ncard_coe_finset]
  dsimp [D]
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  simp [bit]
  split_ifs <;> simp_all

/-- At an occurrence of i as the first label we test the last label.
At an occurrence as the last label we test the first. -/
def weight (i : V n) : ℤ :=
  ∑ l ∈ interior T x y,
    ((if l.headD x = i then 1-bit (T x (l.getLastD x)) else 0) +
     (if l.getLastD x = i then bit (T x (l.headD x)) else 0))

/-- Direct arcs are omitted in both endpoint sums.
An e in the original set of directed arcs is reversed just once. -/
theorem marked_formula
    (hirr : ∀ i, ¬ T i i) (ht : ∀ i j, i ≠ j → (T i j ↔ ¬ T j i)) (hxy : T x y) :
    ((cycles (reverse T x y)).ncard : ℤ) - (cycles T).ncard =
      ∑ i, (bit (T x i)-bit (T y i)) * weight T x y i := by
  have ne : x ≠ y := by rintro rfl; exact hirr x hxy
  have hyx := (ht x y ne).1 hxy
  have a := interior_count T x y x ne
  have b := interior_count T y x x ne.symm
  rw [Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet T x y hxy ne),
    Int.natCast_sub (show 1 ≤ (pathSet T x y).ncard from one_le_pathCount T hirr x y hxy)] at a
  have rev : pathSet T y x \ {[y,x]} = pathSet T y x := by
    ext l
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro (e : l = [y,x])
    rw [e] at h
    exact hyx (List.isChain_pair.1 h.2.1)
  rw [rev, symmetric T y x] at b
  have h := gain_identity_int T hirr ht x y hxy
  unfold pathCount at h
  rw [show ((cycles (reverse T x y)).ncard : ℤ) - (cycles T).ncard =
    ((pathSet T x y).ncard : ℤ) - (↑(1 : ℕ) : ℤ) - (pathSet T y x).ncard by omega,
    a, b, ← sum_sub_distrib]
  simp_rw [weight, Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := interior T x y)]
  apply sum_congr rfl
  intro l hl
  have hl' := (in_interior T x y l).1 hl
  have ne' : l.getLastD x ≠ x := by
    intro he
    have hh := (ends l hl'.1 x).2
    rw [he] at hh
    exact hl'.2.2.2.1 (List.mem_of_mem_getLast? hh)
  have ne'' : l.getLastD x ≠ y := by
    intro he
    have hh := (ends l hl'.1 x).2
    rw [he] at hh
    exact hl'.2.2.2.2 (List.mem_of_mem_getLast? hh)
  have comp (j k : Fin n) (hne : j ≠ k) : bit (T j k) = 1-bit (T k j) := by
    unfold bit
    rw [ht j k hne]
    by_cases h' : T k j <;> simp [h']
  rw [comp _ _ ne', comp _ _ ne'']
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

end
end Adam.Marked
