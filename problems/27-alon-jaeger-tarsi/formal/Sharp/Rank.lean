import Sharp.Shifts

/-!
# The count after two deletions

Here Option I indexes the list after the first deletion. Once the
test is invariant in the direction indexed by none, discard that
slot. The targets still run over the span of the larger list.
-/

namespace AJT.Weights.Frame
open Finset
noncomputable section
variable {K I A D X : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] [Fintype D] [DecidableEq D]
    [AddCommGroup X] [Module K X] [Fintype X]
    (B : Frame K A D)

omit [Nonempty A] in
lemma drop_dot (v : (I → D) → ℝ) (s : Option I → A) :
    B.dot (fun u : Option I → D => v (fun i => u (some i))) s =
      (∑ d, B.u (s none) d) * B.dot v (fun i => s (some i)) := by
  let e : (Option I → D) ≃ D × (I → D) := Equiv.piOptionEquivProd
  let f (x : D × (I → D)) := B.u (s none) x.1 * (v x.2 * B.ev (fun i => s (some i)) x.2)
  have t : (∑ u : Option I → D, f (e u)) = (∑ d, B.u (s none) d) * B.dot v (fun i => s (some i)) := by
    rw [e.sum_comp f,Fintype.sum_prod_type, sum_mul]
    apply Fintype.sum_congr
    intro a
    simp only [dot,f,mul_sum]
  rw [← t]
  apply Fintype.sum_congr
  intro u
  simp only [f,e,Equiv.piOptionEquivProd_apply,ev,Fintype.prod_option]
  ring

lemma hit_all (L : I → X →ₗ[K] K) (hit : ∀ i, Hit L (L i))
    (v : (I → D) → ℝ) (hv : v ≠ 0) (c : I → K) :
    B.detects L v (∑ i, c i • L i) := by
  have move (g : I → K) (S : Finset I) :
      B.detects L v (∑ i ∈ S, g i • L i) ↔ B.detects L v 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj, add_comm, B.test_shift L (L j) (hit j), ih]
  obtain ⟨s,hs⟩ := B.separated v hv
  rw [move, ← move (fun i => B.letter (s i)) univ]
  exact ⟨s, rfl, hs⟩

lemma rest_detect [Nonempty D] (L : Option I → X →ₗ[K] K)
    (hit : ∀ i, Hit L (L i)) (last : Hit (fun i => L (some i)) (L none))
    (v : (I → D) → ℝ) (hv : v ≠ 0) (c : Option I → K) :
    B.detects (fun i => L (some i)) v (∑ i, c i • L i) := by
  let v' (u : Option I → D) := v (fun i => u (some i))
  have nv : v' ≠ 0 := by
    intro e
    apply hv
    funext t
    obtain ⟨d⟩ := (inferInstance : Nonempty D)
    exact congrFun e (Option.elim · d t)
  obtain ⟨s,eq,n⟩ := B.hit_all L hit v' nv c
  unfold assemble at eq
  rw [Fintype.sum_option,add_comm] at eq
  rw [← eq, B.test_shift _ _ last]
  refine ⟨fun i => s (some i),rfl,?_⟩
  intro z
  apply n
  unfold v'
  rw [drop_dot,z,mul_zero]

include B in
theorem count_rest [Nonempty D] (L : Option I → X →ₗ[K] K)
    (hit : ∀ i, Hit L (L i)) (last : Hit (fun i => L (some i)) (L none))
    {J : Type} [Fintype J] (e : J → Option I)
    (separate : ∀ j : J, ∃ y : X, ∀ i : Option I, L i y = (if i = e j then 1 else 0) ∨
      (∀ k, i ≠ e k))
    (he : Function.Injective e) :
    Fintype.card K ^ Fintype.card J * Fintype.card D ^ Fintype.card I ≤
      Fintype.card A ^ Fintype.card I := by
  classical
  let c (f : J → K) (i : Option I) : K := ∑ j, if e j = i then f j else 0
  let W (f : J → K) : X →ₗ[K] K := ∑ i, c f i • L i
  have hi : Function.Injective W := by
    intro f g efg
    funext j
    obtain ⟨y,hy⟩ := separate j
    have hw (u : J → K) : W u y = u j := by
      simp only [W, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [sum_eq_single (e j)]
      · have h : L (e j) y = 1 := by
          rcases hy (e j) with h|h
          · simpa using h
          · exact False.elim (h j rfl)
        simp [h,c,he.eq_iff]
      · intro b _ hb
        rcases hy b with h|h
        · simp [h,hb]
        · have hc : c u b = 0 := sum_eq_zero (fun i _ => if_neg (Ne.symm (h i)))
          rw [hc,zero_mul]
      · simp
    exact (hw f).symm.trans ((congrArg (fun a : X →ₗ[K] K => a y) efg).trans (hw g))
  let P (r : (J → K) → (I → D) → ℝ) (s : I → A) :=
    ∑ f : J → K, if B.assemble (fun i => L (some i)) s = W f then B.dot (r f) s else 0
  let Q : ((J → K) → (I → D) → ℝ) →ₗ[ℝ] ((I → A) → ℝ) :=
    { toFun := P
      map_add' := by
        intro r t
        ext s
        simp only [P, Pi.add_apply, dot, add_mul, sum_add_distrib]
        rw [← sum_add_distrib]
        apply Fintype.sum_congr
        intro f
        split <;> simp
      map_smul' := by
        intro u r
        ext s
        simp only [P, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, dot, mul_sum,
          mul_ite, mul_zero, mul_assoc] }
  have inj : Function.Injective Q := by
    intro r t h
    funext f
    refine sub_eq_zero.mp ?_
    refine Classical.byContradiction (fun hv => ?_)
    obtain ⟨s,hs,ne⟩ := B.rest_detect L hit last (r f - t f) hv (c f)
    change B.assemble (fun i => L (some i)) s = W f at hs
    have ht := congrFun h s
    change P r s = P t s at ht
    simp only [P, hs, hi.eq_iff, Fintype.sum_ite_eq] at ht
    apply ne
    simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at dim
  simpa only [Module.finrank_pi, Fintype.card_fun, sum_const, card_univ, smul_eq_mul] using dim


#print axioms count_rest
end
end AJT.Weights.Frame
