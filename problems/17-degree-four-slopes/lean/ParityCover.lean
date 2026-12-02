import Std

set_option autoImplicit false

namespace DegreeFourSlopes.ParityCover

/-- Edge identifiers have two distinct endpoints. The order of the endpoints
has no effect on the parity boundary. -/
def ends {E V : Type} (endpoints : E → V × V) (edge : E) : List V :=
  [(endpoints edge).1, (endpoints edge).2]

def allEnds {E V : Type} (endpoints : E → V × V) (edges : List E) : List V :=
  edges.flatMap (ends endpoints)

/-- Distinct edges of the same color do not share either endpoint. -/
def Proper {E V C : Type} (endpoints : E → V × V) (color : E → C) : Prop :=
  ∀ e f, e ≠ f → color e = color f →
    ∀ v, v ∈ ends endpoints e → v ∉ ends endpoints f

private theorem allEnds_length {E V : Type} (endpoints : E → V × V) (edges : List E) :
    (allEnds endpoints edges).length = 2 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    simp only [allEnds, List.flatMap_cons, List.length_append, ends, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem monochromatic_matching {E V C : Type} (endpoints : E → V × V) (color : E → C)
    (loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2)
    (proper : Proper endpoints color) (edges : List E) (hn : edges.Nodup)
    (c : C) (hc : ∀ e ∈ edges, color e = c) :
    (allEnds endpoints edges).Nodup := by
  induction edges with
  | nil => exact List.nodup_nil
  | cons e edges ih =>
    obtain ⟨he, hn'⟩ := List.nodup_cons.mp hn
    have hEnds : ∀ v ∈ ends endpoints e, v ∉ allEnds endpoints edges := by
      intro v hv h
      obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp h
      have hcolor := (hc e (by simp)).trans (hc f (by simp [hf])).symm
      exact proper e f (fun heq => he (heq ▸ hf)) hcolor v hv hvf
    have hrest := ih hn' (fun f hf => hc f (by simp [hf]))
    change ((endpoints e).1 :: (endpoints e).2 :: allEnds endpoints edges).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim (loopless e)
        (hEnds _ (by simp [ends])),
      hEnds _ (by simp [ends]), hrest⟩

private theorem count_eq_one_of_nodup {V : Type} [DecidableEq V]
    (v : V) (vertices : List V) (hn : vertices.Nodup) (hv : v ∈ vertices) :
    vertices.count v = 1 := by
  induction vertices with
  | nil => simp at hv
  | cons u vertices ih =>
    obtain ⟨hu, hn'⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp [List.count_eq_zero_of_not_mem hu]
    · have huv : u ≠ v := by
        intro eq
        subst u
        exact hu hv'
      rw [List.count_cons_of_ne huv]
      exact ih hn' hv'

private theorem perm_of_nodup_membership {V : Type} [DecidableEq V]
    (xs ys : List V) (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ v, v ∈ xs ↔ v ∈ ys) :
    xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro v
  by_cases h : v ∈ xs
  · rw [count_eq_one_of_nodup v xs hx h, count_eq_one_of_nodup v ys hy ((hm v).mp h)]
  · rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem (fun k => h ((hm v).mpr k))]

def boundaryAt {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (edges : List E) (v : V) : Bool :=
  (allEnds endpoints edges).count v % 2 == 1

def boundary {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (vertices : List V) (edges : List E) : List V :=
  vertices.filter (boundaryAt endpoints edges)

private theorem boundaryAt_matching {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (edges : List E) (hn : (allEnds endpoints edges).Nodup) (v : V) :
    boundaryAt endpoints edges v = true ↔ v ∈ allEnds endpoints edges := by
  unfold boundaryAt
  by_cases hv : v ∈ allEnds endpoints edges
  · simp [hv, count_eq_one_of_nodup v _ hn hv]
  · simp [hv, List.count_eq_zero_of_not_mem hv]

/-- The odd-incidence boundary of a monochromatic edge set has exactly
twice as many vertices as the set has edges. -/
theorem monochromatic_boundary_size {E V C : Type} [DecidableEq V]
    (endpoints : E → V × V) (color : E → C)
    (loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2) (proper : Proper endpoints color)
    (vertices : List V) (hv : vertices.Nodup) (edges : List E) (he : edges.Nodup)
    (covers : ∀ e ∈ edges, ∀ v ∈ ends endpoints e, v ∈ vertices)
    (c : C) (hc : ∀ e ∈ edges, color e = c) :
    (boundary endpoints vertices edges).length = 2 * edges.length := by
  have hn := monochromatic_matching endpoints color loopless proper edges he c hc
  have hperm : (boundary endpoints vertices edges).Perm (allEnds endpoints edges) := by
    apply perm_of_nodup_membership _ _ (List.filter_sublist.nodup hv) hn
    intro v
    simp only [boundary, List.mem_filter, boundaryAt_matching endpoints edges hn]
    exact ⟨And.right, fun h => ⟨by
      obtain ⟨e, he', hve⟩ := List.mem_flatMap.mp h
      exact covers e he' v hve, h⟩⟩
  exact hperm.length_eq.trans (allEnds_length endpoints edges)

/-- The edge list selected by the symmetric difference of two parity masks. -/
def difference {E : Type} (edges : List E) (a b : E → Bool) : List E :=
  edges.filter (fun e => a e != b e)

private theorem degree_difference_mod {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (edges : List E) (a b : E → Bool) (v : V) :
    (allEnds endpoints (difference edges a b)).count v % 2 =
      ((allEnds endpoints (edges.filter a)).count v +
        (allEnds endpoints (edges.filter b)).count v) % 2 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    cases ha : a e <;> cases hb : b e <;>
      simp only [difference, List.filter_cons, ha, hb, Bool.bne_false, Bool.bne_true,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, allEnds, List.flatMap_cons,
        List.count_append] at ih ⊢ <;> omega

theorem boundary_difference {E V : Type} [DecidableEq V]
    (endpoints : E → V × V) (edges : List E) (a b : E → Bool) (v : V) :
    boundaryAt endpoints (difference edges a b) v =
      (boundaryAt endpoints (edges.filter a) v != boundaryAt endpoints (edges.filter b) v) := by
  unfold boundaryAt
  rw [degree_difference_mod]
  generalize (allEnds endpoints (edges.filter a)).count v = x
  generalize (allEnds endpoints (edges.filter b)).count v = y
  by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1
  · have hz : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hz]
  · have hz : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hz]
  · have hz : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hz]
  · have hz : (x + y) % 2 = 0 := by omega
    have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    simp [hx0, hy0, hz]

/-- If two masks differ only on one color and their odd-incidence boundaries
differ at at most two vertices, the masks differ on at most one edge. -/
theorem masks_differ_at_most_one {E V C : Type} [DecidableEq V]
    (endpoints : E → V × V) (color : E → C)
    (loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2) (proper : Proper endpoints color)
    (vertices : List V) (hv : vertices.Nodup) (edges : List E) (he : edges.Nodup)
    (covers : ∀ e ∈ edges, ∀ v ∈ ends endpoints e, v ∈ vertices)
    (a b : E → Bool) (c : C) (hc : ∀ e ∈ edges, a e ≠ b e → color e = c)
    (hBound : (vertices.filter (fun v =>
      boundaryAt endpoints (edges.filter a) v != boundaryAt endpoints (edges.filter b) v)).length ≤ 2) :
    (difference edges a b).length ≤ 1 := by
  have h := monochromatic_boundary_size endpoints color loopless proper vertices hv
    (difference edges a b) (List.filter_sublist.nodup he)
    (fun e he' => covers e (List.mem_filter.mp he').1)
    c (fun e he' => hc e (List.mem_filter.mp he').1 (bne_iff_ne.mp (List.mem_filter.mp he').2))
  have hfun : boundaryAt endpoints (difference edges a b) = fun v =>
      (boundaryAt endpoints (edges.filter a) v != boundaryAt endpoints (edges.filter b) v) :=
    funext (boundary_difference endpoints edges a b)
  unfold boundary at h
  rw [hfun] at h
  omega

end DegreeFourSlopes.ParityCover

#print axioms DegreeFourSlopes.ParityCover.monochromatic_matching
#print axioms DegreeFourSlopes.ParityCover.monochromatic_boundary_size
#print axioms DegreeFourSlopes.ParityCover.boundary_difference
#print axioms DegreeFourSlopes.ParityCover.masks_differ_at_most_one
