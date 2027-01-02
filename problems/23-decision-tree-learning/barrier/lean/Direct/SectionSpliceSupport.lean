import Direct.SectionSpliceRecovery

/-!
# Recognizing which factors to keep

For a nonempty event the block of a coordinate is retained exactly when
that coordinate has a changing edge. This gives a local test for omitting
full-cube factors. The selected union is the exact support of the internal
event.
-/

open Finset UniformBarrier
namespace Direct.Section.Splice

variable {I : Type} [DecidableEq I] {E A : Event I} {K : Input I → Prop}
    {P : I → Finset I} {D : Finset I} {x y : Input I} {i : I}

def pin (i : I) (b : Bool) (x : Input I) : Input I :=
  fun j => if j = i then b else x j

def edge (E : Event I) (i : I) : Event I :=
  fun x => E (pin i false x) ^^ E (pin i true x)

theorem edge_iff : edge E i x = true ↔ E (pin i false x) ≠ E (pin i true x) := by
  simp [edge]

def Essential (E : Event I) (i : I) : Prop := ∃ x, edge E i x = true

theorem essential_iff :
    Essential E i ↔ ∃ x y, E x = true ∧ E y = false ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro ⟨z, hz⟩
    have diff := edge_iff.mp hz
    have agree : ∀ j, j ≠ i → pin i false z j = pin i true z j :=
      fun j hj => by simp [pin, hj]
    cases a : E (pin i false z) with
    | true =>
      exact ⟨_, _, a, Bool.eq_false_of_not_eq_true (fun e => diff (a.trans e.symm)), agree⟩
    | false =>
      exact ⟨_, _, Bool.eq_true_of_not_eq_false (fun e => diff (a.trans e.symm)), a,
        fun j hj => (agree j hj).symm⟩
  rintro ⟨u, v, hu, hv, eq⟩
  refine ⟨u, edge_iff.mpr ?_⟩
  intro same
  have constant (b : Bool) : E (pin i b u) = E (pin i false u) := by
    cases b
    · rfl
    · exact same.symm
  have p : pin i (u i) u = u := by
    funext j
    by_cases h : j = i <;> simp [pin, h]
  have q : pin i (v i) u = v := by
    funext j
    by_cases h : j = i
    · simp [pin, h]
    · simp [pin, h, eq j h]
  have bad := (constant (u i)).trans (constant (v i)).symm
  simp [p, q, hu, hv] at bad

theorem Split.essential_iff (s : Split E D A K) (nonempty : ∃ w, E w = true) :
    Essential A i ↔ i ∈ D ∧ Essential E i := by
  rw [Splice.essential_iff, Splice.essential_iff]
  constructor
  · rintro ⟨x, y, hx, hy, agree⟩
    have hi : i ∈ D := by
      by_contra out
      have e := s.inside x y (fun j hj => agree j (fun h => out (h ▸ hj)))
      simp [hx, hy] at e
    obtain ⟨w, hw⟩ := nonempty
    have kw := ((s.event _).mp hw).2
    have fixed (z : Input I) : E (splice D z w) = true ↔ A z = true := by
      have inside : A (splice D z w) = A z :=
        s.inside _ _ (fun j hj => by simp [splice, hj])
      have outside : K (splice D z w) ↔ K w :=
        s.outside _ _ (fun j hj => by simp [splice, hj])
      rw [s.event, inside, outside, and_iff_left kw]
    refine ⟨hi, splice D x w, splice D y w, (fixed x).mpr hx,
      Bool.eq_false_of_not_eq_true (fun yes => ?_), ?_⟩
    · have bad := (fixed y).mp yes
      simp [hy] at bad
    intro j hj
    simp [splice, agree j hj]
  rintro ⟨hi, x, y, hx, hy, agree⟩
  obtain ⟨ax, kx⟩ := (s.event _).mp hx
  have ky := (s.outside x y (fun j hj => agree j (fun e => hj (e.symm ▸ hi)))).mp kx
  refine ⟨x, y, ax, Bool.eq_false_of_not_eq_true ?_, agree⟩
  intro ay
  have yes := (s.event _).mpr ⟨ay, ky⟩
  simp [hy] at yes

variable [Fintype I]

theorem Factors.mem_retained_iff (h : Factors E P) (nonempty : ∃ w, E w = true) :
    P i ∈ retained E P ↔ Essential E i := by
  constructor
  · intro keep
    by_contra no
    have stable (u v : Input I) (hu : E u = true)
        (eq : ∀ j, j ≠ i → u j = v j) : E v = true :=
      Bool.eq_true_of_not_eq_false fun bad =>
        no (essential_iff.mpr ⟨u, v, hu, bad, eq⟩)
    have cut : Good E {i} := fun x y _ hy =>
      stable y _ hy (fun j hj => by simp [splice, hj])
    have sub := h.refines _ cut i (mem_singleton_self _)
    obtain ⟨x, bad⟩ := (mem_retained.mp keep).2
    obtain ⟨w, hw⟩ := nonempty
    exact bad ⟨splice {i} x w, stable w _ hw (fun j hj => by simp [splice, hj]),
      fun j hj => by simp [splice, sub hj]⟩
  intro he
  obtain ⟨u, v, hu, hv, eq⟩ := essential_iff.mp he
  refine mem_retained.mpr ⟨mem_blocks _ _, v, ?_⟩
  rintro ⟨z, hz, matchV⟩
  have e : splice (P i) z u = v := by
    funext j
    by_cases hj : j ∈ P i
    · simp [splice, hj, matchV j hj]
    have ne : j ≠ i := fun e => hj (e.symm ▸ h.self i)
    simp [splice, hj, eq j ne]
  have yes := h.good i z u hz hu
  simp [e, hv] at yes

/-- Computing the retained family needs only the changing-edge test on
each coordinate, followed by taking the image under the discovered map. -/
theorem Factors.retained_eq (h : Factors E P) (nonempty : ∃ w, E w = true)
    {visible : I → Bool} (correct : ∀ j, visible j = true ↔ Essential E j) :
    (univ.filter (fun j => visible j = true)).image P = retained E P := by
  ext C
  constructor
  · intro hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact (h.mem_retained_iff nonempty).mpr ((correct _).mp (mem_filter.mp hi).2)
  intro hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_retained.mp hc).1
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,
    (correct _).mpr ((h.mem_retained_iff nonempty).mp hc)⟩, rfl⟩

theorem Factors.mem_selected_iff (h : Factors E P) (s : Split E D A K)
    (nonempty : ∃ w, E w = true) :
    i ∈ (selected E P D).biUnion id ↔ Essential A i := by
  rw [s.essential_iff nonempty, ← h.mem_retained_iff nonempty]
  constructor
  · intro hi
    obtain ⟨C, hc, hin⟩ := mem_biUnion.mp hi
    obtain ⟨ret, sub⟩ := mem_filter.mp hc
    refine ⟨sub hin, ?_⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_retained.mp ret).1
    rwa [h.coherent j i hin]
  · rintro ⟨hi, ret⟩
    exact mem_biUnion.mpr ⟨P i, mem_filter.mpr ⟨ret, h.refines _ s.good i hi⟩, h.self i⟩

end Direct.Section.Splice
