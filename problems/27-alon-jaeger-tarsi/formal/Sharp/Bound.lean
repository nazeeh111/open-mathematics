import Sharp.Fibre

/-! # The cover bound with ratio p / ((p - 1) / 2) -/
namespace AJT.Weights.Path.Sector
open Finset Polynomial
noncomputable section
variable {p h : ℕ} [Fact p.Prime] {I X : Type}
  [Fintype I] [AddCommGroup X] [Module (ZMod p) X] [Fintype X]

private lemma count (odd : p = 2*h+1) (hp : 5 ≤ p)
    (L : Option I → X →ₗ[ZMod p] ZMod p) (bad : Option I → ZMod p)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)
    [DecidableEq I] {J : Type} [Fintype J] (e : J → Option I)
    (separate : ∀ j : J, ∃ y : X, ∀ i : Option I, L i y = (if i = e j then 1 else 0) ∨
      (∀ k, i ≠ e k))
    (he : Function.Injective e) :
    p ^ Fintype.card J * h ^ Fintype.card I ≤ p ^ Fintype.card I := by
  classical
  let c (f : J → ZMod p) (i : Option I) : ZMod p := ∑ j, if e j = i then f j else 0
  let W (f : J → ZMod p) : X →ₗ[ZMod p] ZMod p := ∑ i, c f i • L i
  have hi : Function.Injective W := by
    intro f g efg
    funext j
    obtain ⟨y,hy⟩ := separate j
    have hw (u : J → ZMod p) : W u y = u j := by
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
    exact (hw f).symm.trans ((congrArg (fun a : X →ₗ[ZMod p] ZMod p => a y) efg).trans (hw g))
  obtain ⟨T,F⟩ := every_fibre odd hp L bad cover priv
  let U (i : I) := L (some i)
  let M (s : I → ZMod p) (a : (J → ZMod p) × (I → Fin h)) :=
    if total U s = W a.1 then entry T s a.2 else 0
  have ker (v : ((J → ZMod p) × (I → Fin h)) → ℝ[X])
      (zero : ∀ s, ∑ t, v t * M s t = 0) : v = 0 := by
    funext a
    rcases a with ⟨f,t⟩
    have z : (fun r => v (f,r)) = 0 := by
      by_contra nz
      obtain ⟨s,hs,q⟩ := F _ nz (c f)
      change total U s = W f at hs
      apply q
      have bound := zero s
      rw [Fintype.sum_prod_type] at bound
      simpa only [M,hs,hi.eq_iff,mul_ite,mul_zero,polyForm,Finset.sum_ite_irrel,
        sum_const_zero,Fintype.sum_ite_eq] using bound
    exact congrFun z t
  simpa only [Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin] using
    polynomial_rank M ker

theorem bound (odd : p = 2*h+1) (hp : 5 ≤ p)
    (L : I → X →ₗ[ZMod p] ZMod p) (bad : I → ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    Fintype.card X * h^(Fintype.card I - 1) ≤ p^(Fintype.card I - 1) := by
  classical
  obtain ⟨i,_⟩ := cover 0
  let E := Equiv.optionSubtypeNe i
  let M := fun j => L (E j)
  let a := fun j => bad (E j)
  have cv (x : X) : ∃ j, M j x = a j := by
    obtain ⟨j,t⟩ := cover x
    exact ⟨E.symm j,by simpa [M,a] using t⟩
  have pr : ∀ j, ∃ y, M j y = a j ∧ ∀ k, k ≠ j → M k y ≠ a k := by
    intro j
    obtain ⟨y,h,q⟩ := priv (E j)
    exact ⟨y,h,fun k n => q _ (E.injective.ne n)⟩
  have sp (x : X) (z : ∀ j, M j x = 0) : x = 0 :=
    sep x (fun j => by obtain ⟨k,rfl⟩ := E.surjective j; exact z k)
  obtain ⟨S,hs,du⟩ := Sharp.select M sp
  have sz := Fintype.card_congr E
  rw [Fintype.card_option] at sz
  rw [Sharp.select_size M S hs du,← sz,Nat.add_sub_cancel]
  refine count odd hp M a cv pr (fun j : ↥S => j.val) ?_ Subtype.val_injective
  intro j
  obtain ⟨y,hy⟩ := du j j.property
  refine ⟨y,fun i => ?_⟩
  by_cases e : i ∈ S
  · exact Or.inl (hy _ e)
  exact Or.inr (fun k h => e (h.symm ▸ k.property))

#print axioms bound
end
end AJT.Weights.Path.Sector
