import ChainRuns

/-!
# What the reported capacity and depth mean

A derivation records an actual finite chain tree. Empty gaps have depth zero.
A nonempty node has one level more than its deepest child, with depth one
when there are no children. The area accounting is an equality at every node,
before any truncation to the requested number of tiles.
-/
namespace PalletLoading.ChainRuns
open ChainOrder Chains

def ExactDepth {l : ℕ} (t : Fin l → ℕ) (k : ℕ) : Prop :=
  (∀ i, t i < k) ∧ (k = 1 ∨ ∃ i, t i + 1 = k)

inductive Certified (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | empty {W H} : Certified a b W H 0 0
  | chain {W H l n k} (D : Layout W H l)
      (aligned : D.Divisibility a b ∨ D.Divisibility b a)
      (m t : Fin l → ℕ)
      (child : ∀ i, Certified a b (D.gap i).w (D.gap i).h (m i) (t i))
      (depth : ExactDepth t k)
      (mass : n*(a*b) + (∑ i, area (D.gap i)) = W*H + (∑ i, m i)*(a*b)) :
      Certified a b W H n k

variable {a b W H f d R T n k p : ℕ} {rs : List Run}

theorem Certified.flip (h : Certified a b W H n k) : Certified b a W H n k := by
  induction h with
  | empty => exact .empty
  | chain D aligned m t _ depth mass ih =>
    exact .chain D aligned.symm m t ih depth (by rwa [Nat.mul_comm b a])

theorem Certified.bound (h : Certified a b W H n k) : n*(a*b) ≤ W*H := by
  induction h with
  | empty => simp
  | chain D _ m t _ _ mass ih =>
    have child : (∑ i, m i)*(a*b) ≤ ∑ i, area (D.gap i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => ih i
    omega

theorem Certified.tree (h : Certified a b W H n k) (hn : p ≤ n) : Tree a b W H p := by
  induction h generalizing p with
  | empty =>
    rw [Nat.eq_zero_of_le_zero hn]
    exact .empty
  | chain D aligned m t _ _ mass ih =>
    refine .chain D aligned m (fun i => ih i le_rfl) ?_
    rw [← mass]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _

theorem Certified.pack (ha : 0 < a) (hb : 0 < b) (h : Certified a b W H n k)
    (hn : p ≤ n) : RealPacks W H a b p :=
  (h.tree hn).sound ha hb

private theorem le_peak {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ peak xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact Nat.le_max_left _ _
    · exact (ih tail).trans (Nat.le_max_right _ _)

private theorem peak_hit (xs : List ℕ) : peak xs = 0 ∨ peak xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [peak]
    by_cases h : peak xs ≤ x
    · exact Or.inr (by rw [max_eq_left h]; simp)
    rw [max_eq_right (by omega : x ≤ peak xs)]
    exact ih.imp_right (fun t => List.mem_cons_of_mem _ t)

/-- Sorting and repetition preserve the maximum child depth, including
the case of an empty run list. -/
theorem Arrangement.depth (A : Arrangement a b f d W H rs) (t : Run → ℕ) :
    ExactDepth (fun i => t (A.origin i)) (peak (rs.map t) + 1) := by
  constructor
  · intro i
    exact Nat.lt_succ_of_le (le_peak (List.mem_map_of_mem (A.recorded i)))
  · rcases peak_hit (rs.map t) with h|h
    · exact Or.inl (by rw [h])
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := A.represented r hr
    exact Or.inr ⟨i, by simp only [hi, eq]⟩

/-- The compressed node arithmetic gives a tree with the computed capacity
and depth, even if equal moves carry distinct child references. -/
theorem certify_runs (ha : 0 < a) (hb : 0 < b) (pos : ∀ r ∈ rs, 0 < r.copies)
    (h : ∀ r ∈ rs, Sign a b f d r.move) (ok : budgetsOK a b R T rs = true)
    (count depth : Run → ℕ)
    (child : ∀ r ∈ rs, Certified a b (width a b f r.move) (height a b d r.move)
      (count r) (depth r))
    (mass : n*(a*b) + total rs (fun r => fee a b f d r.move) =
      (f*b+a*R)*(d*a+b*T) + total rs count * (a*b)) :
    Certified a b (f*b+a*R) (d*a+b*T) n (peak (rs.map depth) + 1) := by
  obtain ⟨A⟩ := arrange ha hb pos h ok
  refine .chain A.layout (Or.inl A.aligned) (fun i => count (A.origin i))
    (fun i => depth (A.origin i)) ?_ (A.depth depth) ?_
  · intro i
    rw [(A.dim i).1, (A.dim i).2]
    exact child _ (A.recorded i)
  · rwa [A.gap_area, A.weighted count]

#print axioms Certified.flip
#print axioms Certified.bound
#print axioms Certified.tree
#print axioms Certified.pack
#print axioms Arrangement.depth
#print axioms certify_runs

end PalletLoading.ChainRuns
