import Sharp.Hyperplanes
import Sharp.Reduction

/-!
# Two additional affine hyperplanes

For a minimal cover, project to its coordinate image. The two
independent lists each project onto all assignments on their own
surviving coordinates.
-/
namespace AJT
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
    {X I J : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype I] [Fintype J]

abbrev K (p : ℕ) := ZMod p

omit [Fintype I] in
private lemma lower [DecidableEq J] {Y : Type} [Fintype Y] (v : X → Y)
    (L : I → X →ₗ[K p] K p)
    (read : ∀ x y, v x = v y → ∀ i, L i x = L i y)
    (e : J → I)
    (dual : ∀ i, ∃ y, ∀ j, L (e j) y = if j=i then 1 else 0) :
    p ^ Fintype.card J ≤ Fintype.card Y := by
  choose u hu using dual
  let a (f : J → K p) := ∑ j, f j • u j
  have val (f : J → K p) (i : J) : L (e i) (a f) = f i := by
    simp only [a,map_sum,map_smul,smul_eq_mul,hu,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq]
  have inj : Function.Injective (fun f : J → K p => v (a f)) := by
    intro f g eq
    funext i
    exact (val f i).symm.trans ((read _ _ eq (e i)).trans (val g i))
  simpa only [Fintype.card_fun,K,ZMod.card] using Fintype.card_le_of_injective _ inj

private lemma no_cover (hp : 11 ≤ p) [DecidableEq I] (L : I → X →ₗ[K p] K p)
    (bad : I → K p) (nz : ∀ i, ∃ x, L i x ≠ 0)
    (ir : Cosets.Irred (fun i x => L i x = bad i))
    (a b : I → Prop) [DecidablePred a] [DecidablePred b]
    (size : Fintype.card I ≤ Fintype.card {i // a i} + Fintype.card {i // b i} + 2)
    (da : ∀ i : {i // a i}, ∃ y, ∀ j : {i // a i}, L j.val y = if j=i then 1 else 0)
    (db : ∀ i : {i // b i}, ∃ y, ∀ j : {i // b i}, L j.val y = if j=i then 1 else 0) :
    False := by
  classical
  let E : X →ₗ[K p] (I → K p) := LinearMap.pi L
  let Y := LinearMap.range E
  let v (x : X) : Y := ⟨E x,x,rfl⟩
  let g (i : I) : Y →ₗ[K p] K p :=
    { toFun := fun x => x.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have read (x y : X) (e : v x = v y) (i : I) : L i x = L i y :=
    congrArg (fun z => g i z) e
  have sur : Function.Surjective v := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have sep (x : Y) (h : ∀ i, g i x = 0) : x = 0 := Subtype.ext (funext h)
  have cover (y : Y) : ∃ i, g i y = bad i := by
    obtain ⟨x,rfl⟩ := sur y
    exact ir.1 x
  have priv (j : I) : ∃ y, g j y = bad j ∧ ∀ i, i ≠ j → g i y ≠ bad i := by
    obtain ⟨x,h,k⟩ := ir.2 j
    exact ⟨v x,h,k⟩
  letI := Fintype.ofFinite Y
  have hi := Weights.Path.Sharp.hyperplanes (by omega : 3 ≤ p) g bad sep cover priv
  let m := Fintype.card I - 2
  have pos : 0 < m := by
    obtain ⟨i,_⟩ := ir.1 0
    obtain ⟨x,hx⟩ := nz i
    have large := Fintype.one_lt_card_iff_nontrivial.mpr
      (show Nontrivial Y from ⟨v x,0,fun e => hx (congrArg (fun z => z.val i) e)⟩)
    by_contra! h
    change Fintype.card Y ≤ 3^m at hi
    rw [le_antisymm h (Nat.zero_le _),pow_zero] at hi
    exact (not_lt.mpr hi) large
  have low := Nat.mul_le_mul (lower v L read (fun j : {i // a i} => j.val) da)
    (lower v L read (fun j : {i // b i} => j.val) db)
  rw [← pow_add] at low
  have bound : p^m ≤ (3^2)^m := by
    have le : m ≤ Fintype.card {i // a i} + Fintype.card {i // b i} := by unfold m; omega
    apply (Nat.pow_le_pow_right (by omega : 0<p) le).trans (low.trans _)
    rw [pow_right_comm, pow_two]
    exact Nat.mul_le_mul hi hi
  exact (not_lt.mpr bound) (Nat.pow_lt_pow_left (by omega) pos.ne')

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The entries of the input and the output have arbitrary forbidden
values. In addition every member of a list of at most two nonzero
linear functionals can have one prescribed forbidden value. -/
theorem two_extra (hp : 11 ≤ p) (M : Matrix ι ι (K p)) (hm : IsUnit M)
    (a b : ι → K p) (R : J → (ι → K p) →ₗ[K p] K p)
    (c : J → K p) (nz : ∀ j, ∃ y, R j y ≠ 0) (few : Fintype.card J ≤ 2) :
    ∃ x : ι → K p, (∀ i, x i ≠ a i) ∧ (∀ i, M.mulVec x i ≠ b i) ∧
      ∀ j, R j x ≠ c j := by
  classical
  have sur : Function.Surjective M.mulVec := by
    obtain ⟨N,hN⟩ := hm
    subst M
    intro y
    refine ⟨Matrix.mulVec (↑(N⁻¹) : Matrix ι ι (K p)) y, ?_⟩
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
  let T := (ι ⊕ ι) ⊕ J
  let L : T → (ι → K p) →ₗ[K p] K p :=
    Sum.elim (Sum.elim (fun i => LinearMap.proj i) (Weights.Frame.row M)) R
  let bad : T → K p := Sum.elim (Sum.elim a b) c
  have nonzero (t : T) : ∃ x, L t x ≠ 0 := by
    rcases t with (i|i)|j
    · exact ⟨fun _ => 1,one_ne_zero⟩
    · obtain ⟨y,hy⟩ := sur (fun _ => 1)
      exact ⟨y,show M.mulVec y i ≠ 0 by rw [hy]; exact one_ne_zero⟩
    exact nz j
  by_contra no
  have cv (x : ι → K p) : ∃ i, L i x = bad i := by
    by_contra! h
    exact no ⟨x,fun i => h (.inl (.inl i)),fun i => h (.inl (.inr i)),fun j => h (.inr j)⟩
  obtain ⟨s,ir⟩ := Cosets.minimal _ cv
  let f (i : ι) : T := .inl (.inl i)
  let g (i : ι) : T := .inl (.inr i)
  let h (j : J) : T := .inr j
  let P (t : ↥s) := ∃ i, f i = t.val
  let Q (t : ↥s) := ∃ i, g i = t.val
  have rem (t : ↥s) (np : ¬P t) (nq : ¬Q t) : ∃ j, h j = t.val := by
    rcases t with ⟨(i|i)|j,m⟩
    · exact False.elim (np ⟨i,rfl⟩)
    · exact False.elim (nq ⟨i,rfl⟩)
    exact ⟨j,rfl⟩
  let u : ↥s → ({t // P t} ⊕ {t // Q t}) ⊕ J := fun t =>
    if p : P t then .inl (.inl ⟨t,p⟩)
    else if q : Q t then .inl (.inr ⟨t,q⟩)
    else .inr (rem t p q).choose
  have size : Fintype.card (↥s) ≤ Fintype.card {t // P t} + Fintype.card {t // Q t} + 2 := by
    let r : ({t // P t} ⊕ {t // Q t}) ⊕ J → T :=
      Sum.elim (Sum.elim (fun t => t.val.val) (fun t => t.val.val)) h
    have inv (t : ↥s) : r (u t) = t.val := by
      unfold u
      split
      · rfl
      split
      · rfl
      next hp hq => exact (rem t hp hq).choose_spec
    have inj : Function.Injective u := fun i j e =>
      Subtype.ext ((inv i).symm.trans ((congrArg r e).trans (inv j)))
    have bnd := Fintype.card_le_of_injective u inj
    rw [Fintype.card_sum,Fintype.card_sum] at bnd
    omega
  apply no_cover hp (fun t : ↥s => L t.val) (fun t => bad t.val) (fun t => nonzero t.val)
    ir P Q size
  · intro i
    obtain ⟨k,ek⟩ := i.property
    refine ⟨Pi.single k 1,?_⟩
    intro j
    obtain ⟨l,el⟩ := j.property
    have t : j=i ↔ l=k := by
      rw [← Subtype.val_inj,← Subtype.val_inj,← el,← ek]
      exact ⟨fun z => Sum.inl.inj (Sum.inl.inj z),fun z => by rw [z]⟩
    simp only [← el,t]
    change (Pi.single k 1 : ι → K p) l = _
    simp [Pi.single_apply]
  intro i
  obtain ⟨k,ek⟩ := i.property
  obtain ⟨y,hy⟩ := sur (Pi.single k 1)
  refine ⟨y,?_⟩
  intro j
  obtain ⟨l,el⟩ := j.property
  have t : j=i ↔ l=k := by
    rw [← Subtype.val_inj,← Subtype.val_inj,← el,← ek]
    exact ⟨fun z => Sum.inr.inj (Sum.inl.inj z),fun z => by rw [z]⟩
  simp only [← el,t]
  change M.mulVec y l = _
  simp [hy,Pi.single_apply]

#print axioms two_extra
end
end AJT
