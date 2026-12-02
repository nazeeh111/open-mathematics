import Std

set_option autoImplicit false

namespace DegreeFourSlopes.FrameExpansion

def sumOver {A : Type} (items : List A) (term : A → Nat) : Nat :=
  (items.map term).sum

private theorem sumOver_append {A : Type} (xs ys : List A) (f : A → Nat) :
    sumOver (xs ++ ys) f = sumOver xs f + sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => simpa [sumOver, Nat.add_assoc] using congrArg (f x + ·) ih

private theorem sumOver_add {A : Type} (xs : List A) (f g : A → Nat) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

private theorem sumOver_mul {A : Type} (xs : List A) (m : Nat) (f : A → Nat) :
    sumOver xs (fun x => m * f x) = m * sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, Nat.mul_add, sumOver] at ih ⊢; rw [ih]

private theorem sumOver_mono {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumOver xs f ≤ sumOver xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    exact Nat.add_le_add hx hxs

private theorem sumOver_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOver xs (fun x => sumOver ys (f x)) =
      sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [sumOver] using ih
  | cons x xs ih =>
    change sumOver ys (f x) + sumOver xs (fun z => sumOver ys (f z)) =
      sumOver ys (fun y => f x y + sumOver xs (fun z => f z y))
    rw [sumOver_add, ih]

private theorem sumOver_indicator {A : Type} (xs : List A) (p : A → Bool) :
    sumOver xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if p x then 1 else 0) + sumOver xs (fun y => if p y then 1 else 0) = _
    rw [ih]
    cases h : p x <;> simp [h, Nat.add_comm]

private theorem interval_count (n lo hi : Nat) (hle : lo ≤ hi) :
    sumOver (List.range n) (fun t => if lo ≤ t ∧ t < hi then 1 else 0) =
      min n hi - min n lo := by
  induction n with
  | zero => simp [sumOver]
  | succ n ih =>
    rw [List.range_succ, sumOver_append, ih]
    change min n hi - min n lo + (if lo ≤ n ∧ n < hi then 1 else 0) =
      min (n + 1) hi - min (n + 1) lo
    by_cases h1 : lo ≤ n
    · by_cases h2 : n < hi
      · have h3 : n + 1 ≤ hi := by omega
        have h4 : lo ≤ n + 1 := by omega
        simp [Nat.min_eq_right h1, Nat.min_eq_right h4, Nat.min_eq_left (Nat.le_of_lt h2),
          Nat.min_eq_left h3, h1, h2]
        omega
      · have h3 : hi ≤ n := by omega
        have h4 : hi ≤ n + 1 := by omega
        have h5 : lo ≤ n + 1 := by omega
        simp [Nat.min_eq_right h1, Nat.min_eq_right h3, Nat.min_eq_right h4,
          Nat.min_eq_right h5, h1, h2]
    · have h2 : n ≤ lo := by omega
      have h3 : n + 1 ≤ lo := by omega
      have h4 : n ≤ hi := by omega
      have h5 : n + 1 ≤ hi := by omega
      simp [Nat.min_eq_left h2, Nat.min_eq_left h3, Nat.min_eq_left h4, Nat.min_eq_left h5, h1]

def cutSize {V : Type} (edges : List (V × V)) (inside : V → Bool) : Nat :=
  (edges.filter fun (u, v) => inside u != inside v).length

def edgeVariation {V : Type} (w : V → Nat) (edge : V × V) : Nat :=
  max (w edge.1) (w edge.2) - min (w edge.1) (w edge.2)

def vertexCount {V : Type} (vertices : List V) (inside : V → Bool) : Nat :=
  (vertices.filter inside).length

private theorem crossing_interval (a b t : Nat) :
    ((decide (t < a) : Bool) != decide (t < b)) =
      decide (min a b ≤ t ∧ t < max a b) := by
  by_cases h : a ≤ b
  · simp only [Nat.min_eq_left h, Nat.max_eq_right h]
    by_cases h1 : t < a <;> by_cases h2 : t < b <;> by_cases h3 : a ≤ t <;>
      simp only [h1, h2, h3, false_and, true_and, decide_true, decide_false] <;>
      first | rfl | omega
  · have h' : b ≤ a := by omega
    simp only [Nat.min_eq_right h', Nat.max_eq_left h']
    by_cases h1 : t < a <;> by_cases h2 : t < b <;> by_cases h3 : b ≤ t <;>
      simp only [h1, h2, h3, false_and, true_and, decide_true, decide_false] <;>
      first | rfl | omega

/-- Summing over the cuts at levels 0 through N−1 counts each edge
exactly the absolute difference of its nonnegative integer weights.
An edge occurs once in the list for each edge to be counted. -/
theorem finite_coarea {V : Type} (edges : List (V × V)) (w : V → Nat) (N : Nat)
    (hN : ∀ e ∈ edges, w e.1 ≤ N ∧ w e.2 ≤ N) :
    sumOver (List.range N) (fun t => cutSize edges (fun v => decide (t < w v))) =
      sumOver edges (edgeVariation w) := by
  simp only [cutSize, ← sumOver_indicator]
  rw [sumOver_swap]
  unfold sumOver
  congr 1
  apply List.map_congr_left
  intro e he
  change sumOver (List.range N)
    (fun t => if (decide (t < w e.1) : Bool) != decide (t < w e.2) then 1 else 0) = _
  simp only [crossing_interval, decide_eq_true_eq]
  have hb := hN e he
  rw [interval_count N _ _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)),
    Nat.min_eq_right (Nat.max_le.mpr hb),
    Nat.min_eq_right (Nat.le_trans (Nat.min_le_left _ _) hb.1)]
  rfl

/-- Summing the sizes of the positive superlevel sets counts each vertex
with multiplicity equal to its weight. -/
theorem finite_layer_count {V : Type} (vertices : List V) (w : V → Nat) (N : Nat)
    (hN : ∀ v ∈ vertices, w v ≤ N) :
    sumOver (List.range N) (fun t => vertexCount vertices (fun v => decide (t < w v))) =
      sumOver vertices w := by
  simp only [vertexCount, ← sumOver_indicator, decide_eq_true_eq]
  rw [sumOver_swap]
  unfold sumOver
  congr 1
  apply List.map_congr_left
  intro v hv
  change sumOver (List.range N) (fun t => if t < w v then 1 else 0) = w v
  simpa [Nat.min_eq_right (hN v hv)] using interval_count N 0 (w v) (Nat.zero_le _)

/-- Any superlevel set has size at most the support of the weight. -/
theorem level_count_le_support {V : Type} (vertices : List V) (w : V → Nat) (t : Nat) :
    vertexCount vertices (fun v => decide (t < w v)) ≤
      vertexCount vertices (fun v => decide (0 < w v)) := by
  unfold vertexCount
  have h : (vertices.filter (fun v => decide (t < w v))).filter
      (fun v => decide (0 < w v)) = vertices.filter (fun v => decide (t < w v)) := by
    rw [List.filter_filter]
    congr
    funext v
    by_cases hv : t < w v
    · simp [hv, show 0 < w v by omega]
    · simp [hv]
  have h' : (vertices.filter (fun v => decide (0 < w v))).filter
      (fun v => decide (t < w v)) = vertices.filter (fun v => decide (t < w v)) := by
    rw [List.filter_filter] at h ⊢
    simpa only [Bool.and_comm] using h
  rw [← h']
  exact List.length_filter_le _ _

/-- If every set of at most half the vertices expands at rate r/s, then a
nonnegative integer weight supported on at most half the vertices obeys
the corresponding weighted expansion inequality. Scaling rational
weights and the expansion rate gives the integer formulation here. -/
theorem weighted_expansion {V : Type} (vertices : List V) (edges : List (V × V))
    (w : V → Nat) (N r s : Nat)
    (hv : ∀ v ∈ vertices, w v ≤ N)
    (he : ∀ e ∈ edges, w e.1 ≤ N ∧ w e.2 ≤ N)
    (hSupport : 2 * vertexCount vertices (fun v => decide (0 < w v)) ≤ vertices.length)
    (hExpand : ∀ inside : V → Bool, 2 * vertexCount vertices inside ≤ vertices.length →
      r * vertexCount vertices inside ≤ s * cutSize edges inside) :
    r * sumOver vertices w ≤ s * sumOver edges (edgeVariation w) := by
  rw [← finite_layer_count vertices w N hv, ← finite_coarea edges w N he,
    ← sumOver_mul, ← sumOver_mul]
  apply sumOver_mono
  intro t _
  apply hExpand
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (level_count_le_support vertices w t)) hSupport

private theorem sumOver_const {A : Type} (items : List A) (c : Nat) :
    sumOver items (fun _ => c) = c * items.length := by
  induction items with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change c + sumOver xs (fun _ => c) = c * (xs.length + 1)
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Finite distributions of common integer mass M on the frames give the
summed expansion inequality. The per-edge absolute variation of the
distributions is bounded by B in the same units. -/
theorem summed_expansion {V A : Type} (vertices : List V) (edges : List (V × V))
    (atoms : List A) (mass : A → V → Nat) (N r s M B : Nat)
    (hv : ∀ a ∈ atoms, ∀ v ∈ vertices, mass a v ≤ N)
    (he : ∀ a ∈ atoms, ∀ e ∈ edges, mass a e.1 ≤ N ∧ mass a e.2 ≤ N)
    (hSupport : ∀ a ∈ atoms,
      2 * vertexCount vertices (fun v => decide (0 < mass a v)) ≤ vertices.length)
    (hExpand : ∀ inside : V → Bool, 2 * vertexCount vertices inside ≤ vertices.length →
      r * vertexCount vertices inside ≤ s * cutSize edges inside)
    (hMass : ∀ v ∈ vertices, sumOver atoms (fun a => mass a v) = M)
    (hVariation : ∀ e ∈ edges, sumOver atoms (fun a => edgeVariation (mass a) e) ≤ B) :
    r * (M * vertices.length) ≤ s * (B * edges.length) := by
  have hsum := sumOver_mono atoms (fun a => r * sumOver vertices (mass a))
    (fun a => s * sumOver edges (edgeVariation (mass a)))
    (fun a ha => weighted_expansion vertices edges (mass a) N r s
      (hv a ha) (he a ha) (hSupport a ha) hExpand)
  rw [sumOver_mul, sumOver_mul, sumOver_swap atoms vertices, sumOver_swap atoms edges] at hsum
  have hleft : sumOver vertices (fun v => sumOver atoms (fun a => mass a v)) =
      M * vertices.length := by
    rw [← sumOver_const vertices M]
    unfold sumOver
    congr 1
    exact List.map_congr_left hMass
  have hright : sumOver edges (fun e => sumOver atoms (fun a => edgeVariation (mass a) e)) ≤
      B * edges.length := by
    rw [← sumOver_const edges B]
    exact sumOver_mono edges _ _ hVariation
  rw [hleft] at hsum
  exact Nat.le_trans hsum (Nat.mul_le_mul_left s hright)

end DegreeFourSlopes.FrameExpansion

#print axioms DegreeFourSlopes.FrameExpansion.finite_coarea
#print axioms DegreeFourSlopes.FrameExpansion.finite_layer_count
#print axioms DegreeFourSlopes.FrameExpansion.weighted_expansion

#print axioms DegreeFourSlopes.FrameExpansion.summed_expansion
