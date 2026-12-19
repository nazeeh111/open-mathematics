import Sharp.Transport
import Sharp.Hyperplanes

/-!
# The one-deletion estimate

Use a single parameter for the entire cover. Each private point
specifies a different interpolation node. All tests transported in
this way are identities in the same polynomial ring.
-/
namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {I X : Type}
  [Fintype I] [DecidableEq I] [AddCommGroup X] [Module (ZMod p) X] [Fintype X]

omit [Fact p.Prime] in
lemma shorten (T : Curve p (Option I)) (v : (I → Fin h) → ℝ[X])
    (s : Option I → ZMod p) :
    polyForm T (fun u : Option I → Fin h => v (fun i => u (some i))) s =
      (∑ d : Fin h, T none (s none) ^ d.val) *
        polyForm (fun i => T (some i)) v (fun i => s (some i)) := by
  let e : (Option I → Fin h) ≃ Fin h × (I → Fin h) := Equiv.piOptionEquivProd
  let f (x : Fin h × (I → Fin h)) := T none (s none)^x.1.val *
    (v x.2 * entry (fun i => T (some i)) (fun i => s (some i)) x.2)
  have t : (∑ u : Option I → Fin h, f (e u)) =
      (∑ d : Fin h, T none (s none) ^ d.val) *
        polyForm (fun i => T (some i)) v (fun i => s (some i)) := by
    rw [e.sum_comp f,Fintype.sum_prod_type,sum_mul]
    apply Fintype.sum_congr
    intro a
    simp only [polyForm,f,mul_sum]
  rw [← t]
  apply Fintype.sum_congr
  intro u
  simp only [f,e,Equiv.piOptionEquivProd_apply,entry,Fintype.prod_option]
  ring

lemma every_fibre (odd : p = 2*h+1) (hp : 5 ≤ p)
    (L : Option I → X →ₗ[ZMod p] ZMod p) (bad : Option I → ZMod p)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    ∃ T : Curve p I, ∀ v : (I → Fin h) → ℝ[X], v ≠ 0 →
      ∀ c : Option I → ZMod p,
        realizes T (fun i => L (some i)) v (∑ i, c i • L i) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨z,lt,root,decr⟩ := decreasing_root h hh
  choose y hy miss using priv
  let b (j i : Option I) := if i=j then 1 else L i (y j) - bad i
  have nb (j i : Option I) : b j i ≠ 0 := by
    unfold b
    split
    · exact one_ne_zero
    next n => exact sub_ne_zero.mpr (miss j i n)
  have hit (j : Option I) (x : X) (ne : L j x ≠ 0) :
      ∃ i, i ≠ j ∧ L i x = b j i := by
    obtain ⟨i,h⟩ := cover (y j-x)
    rw [map_sub] at h
    have n : i ≠ j := by
      rintro rfl
      rw [hy] at h
      exact ne (sub_eq_self.mp h)
    exact ⟨i,n,by unfold b; rw [if_neg n,← h,sub_sub_cancel]⟩
  let T (i : Option I) (a : ZMod p) := interp (fun j => tau z (a*b j i))
  have val (j i : Option I) (a : ZMod p) : (T i a).eval (node j) = tau z (a*b j i) :=
    interp_at _ _
  have inject (i : Option I) : Function.Injective (fun a => (T i a).eval (node (none : Option I))) := by
    intro a d eq
    dsimp only at eq
    rw [val,val] at eq
    exact mul_right_cancel₀ (nb _ _) (tau_inj odd root decr eq)
  have act (j : Option I) (v : (Option I → Fin h) → ℝ[X])
      (w : X →ₗ[ZMod p] ZMod p) (a : ZMod p) :
      realizes T L v (w + a • L j) ↔ realizes T L v w :=
    transport odd hp root decr lt L _ (b j) (nb j) T (node j) (val j)
      (by intro x n; obtain ⟨i,_,e⟩ := hit j x n; exact ⟨i,e⟩) v w a
  let U := fun i => T (some i)
  let M := fun i => L (some i)
  have dropped (v : (I → Fin h) → ℝ[X]) (w : X →ₗ[ZMod p] ZMod p) (a : ZMod p) :
      realizes U M v (w + a • L none) ↔ realizes U M v w := by
    apply transport odd hp root decr lt M _ (fun i => b none (some i))
      (fun _ => nb _ _) U (node (none : Option I)) (fun i => val none (some i))
    intro x n
    obtain ⟨_|i,no,eq⟩ := hit none x n
    · exact (no rfl).elim
    exact ⟨i,eq⟩
  refine ⟨U,fun v nz c => ?_⟩
  let v' (u : Option I → Fin h) := v (fun i => u (some i))
  have nv : v' ≠ 0 := by
    intro e
    apply nz
    funext t
    exact congrFun e (Option.elim · (⟨0,hh⟩ : Fin h) t)
  have move (g : Option I → ZMod p) (S : Finset (Option I)) :
      realizes T L v' (∑ i ∈ S, g i • L i) ↔ realizes T L v' 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [sum_insert hj,add_comm,act,ih]
  have good : realizes T L v' (∑ i, c i • L i) := by
    obtain ⟨s,q⟩ := separate hh (by omega : h≤p) T (node (none : Option I)) inject v' nv
    rw [move,← move s univ]
    exact ⟨s,rfl,q⟩
  obtain ⟨s,eq,n⟩ := good
  unfold total at eq
  rw [Fintype.sum_option,add_comm] at eq
  rw [← eq,dropped]
  refine ⟨fun i => s (some i),rfl,?_⟩
  intro fail
  apply n
  unfold v'
  rw [shorten,fail,mul_zero]

#print axioms every_fibre
end
end AJT.Weights.Path.Sector
