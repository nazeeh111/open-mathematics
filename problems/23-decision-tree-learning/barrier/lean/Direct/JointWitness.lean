import Direct.Predict

/-! Choosing witnesses for the exact vector of a sampled parity,
and separately for every input to a failed predicate. -/

open Finset Direct.Coding
open scoped BigOperators Classical
noncomputable section
namespace Direct.Parity

variable {m N J h g d l t T a : ℕ} {I F : Type}
  {E : Hom m N} {z : Family N J h g} {B : Finset (Fin (2*g))}

def positions (b : Block N J h) : Finset (Fin N) :=
  univ.image fun i : Fin (8*h) × Fin (512*J) => (b i.1 i.2).1

theorem cost (b : Block N J h) : (positions b).card ≤ (8*h)*(512*J) := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem same_block {x y : Word N} {b : Block N J h}
    (hit : ∀ p ∈ positions b, x p = y p) : measure b x = measure b y := by
  funext j
  change sample (b j) x = sample (b j) y
  rw [sample,LinearMap.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  have eq := hit _ (mem_image_of_mem (fun i : Fin (8*h) × Fin (512*J) =>
      (b i.1 i.2).1) (mem_univ (j,u)))
  by_cases active : (b j u).2 = true <;> simp [gate,active,eq]

theorem project (L : Hom J m) :
    ∃ (d : ℕ) (V : Hom d m), Function.Injective V ∧ d ≤ J ∧
      (∀ y, L y ∈ LinearMap.range V) ∧ ∀ x ∈ LinearMap.range V, ∃ y, L y = x := by
  let R := LinearMap.range L
  let e := (Module.finBasis Bit R).equivFun.symm
  have cap := LinearMap.finrank_range_le L
  rw [show Module.finrank Bit (Word J) = J by simp [Word,Module.finrank_pi]] at cap
  refine ⟨_,R.subtype.comp e.toLinearMap,Subtype.val_injective.comp e.injective,cap,?_,?_⟩
  · intro y
    obtain ⟨u,eq⟩ := e.surjective (⟨L y,y,rfl⟩ : R)
    exact ⟨u,congrArg Subtype.val eq⟩
  rintro _ ⟨u,rfl⟩
  exact LinearMap.mem_range.mp (e u).property

def Scope (pred : F → Word m → Prop) (inputs : F → Finset (Fin m)) (a : ℕ) :=
  (∀ c, (inputs c).card ≤ a) ∧ ∀ c x y,
    (∀ j ∈ inputs c, x j = y j) → pred c x → pred c y

def amount (J h l t a T : ℕ) :=
  J*l*(l*t) + rounds J*((8*h)*(512*J))*(l*t) + 2^(4*T)*a*(l*t)

variable {allow : I → Word m → Prop} {C : Word m → Word J}
  {L : Hom J m} {P : Hom J N} {pred : F → Word m → Prop}
  {inputs : F → Finset (Fin m)} [DecidableEq I]

theorem attach_parities (ok : Consistent allow E C L P l t)
    (S : Finset (Fin (2*g))) (size : S.card ≤ rounds J) (z : Family N J h g) :
    ∃ D : Finset I, D.card ≤ J*l*(l*t)+rounds J*((8*h)*(512*J))*(l*t) ∧
      ∀ x, Pass allow D x → ∀ i ∈ S,
        measure (z i) (E x) = measure (z i) (E (L (C x))) := by
  obtain ⟨base,short,valid⟩ := ok.2.2
  let U := S.biUnion (fun i => positions (z i))
  have cap : U.card ≤ rounds J*((8*h)*(512*J)) :=
    (card_biUnion_le_card_mul _ _ _ (fun _ _ => cost _)).trans (Nat.mul_le_mul_right _ size)
  obtain ⟨D,bound,force⟩ := gather (v := fun i x => E x i)
    (w := fun i x => P (C x) i) U cap (fun i _ => ok.2.1 i)
  refine ⟨base ∪ D,(card_union_le _ _).trans (Nat.add_le_add short bound),?_⟩
  intro x hx i hi
  rw [valid x (hx.mono subset_union_left)]
  exact same_block (fun j hj => force x (hx.mono subset_union_right) j
    (mem_biUnion.mpr ⟨i,hi,hj⟩))

omit [DecidableEq I] in
theorem attach_predicates (ok : Consistent allow E C L P l t) (arity : Scope pred inputs a)
    (Y : Finset (Word m)) (small : Y.card ≤ 2^(4*T)) (fails : ∀ x ∈ Y, ∃ c, ¬pred c x) :
    ∃ (D : Finset I) (Q : Finset F), D.card ≤ 2^(4*T)*a*(l*t) ∧ Q.card ≤ 2^(4*T) ∧
      ∀ x, Pass allow D x → L (C x) ∈ Y → ¬(∀ c ∈ Q, pred c x) := by
  by_cases empty : Y = ∅
  · exact ⟨∅,∅,by simp,by simp,by simp [empty]⟩
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  haveI : Nonempty F := ⟨(fails v hv).choose⟩
  choose! c bad using fails
  let Q := Y.image c
  have few : Q.card ≤ 2^(4*T) := card_image_le.trans small
  let R := Q.biUnion inputs
  have bound : R.card ≤ 2^(4*T)*a :=
    (card_biUnion_le_card_mul Q inputs a (fun i _ => arity.1 i)).trans (Nat.mul_le_mul_right _ few)
  obtain ⟨D,cap,force⟩ := gather (v := fun i x => x i)
    (w := fun i x => L (C x) i) R bound (fun i _ => ok.1 i)
  refine ⟨D,Q,cap,few,?_⟩
  intro x hx inside good
  have mem : c (L (C x)) ∈ Q := mem_image_of_mem _ inside
  exact bad _ inside (arity.2 _ _ _ (fun i hi =>
    force x hx i (mem_biUnion.mpr ⟨_,mem,hi⟩)) (good _ mem))

theorem joint_witness (rank : ¬failure E z)
    (ok : Consistent allow E C L P l t) (arity : Scope pred inputs a)
    (lists : Lists h g) (few : B.card ≤ g) (light : ∀ i ∉ B, (lists i).card ≤ T)
    (fails : ¬∃ y, ∀ c, pred c (L y)) :
    ∃ (D : Finset I) (S : Finset (Fin (2*g))) (Q : Finset F),
      D.card ≤ amount J h l t a T ∧ S.card ≤ rounds J ∧ Q.card ≤ 2^(4*T) ∧
      (∀ i ∈ S, i ∉ B) ∧
      ¬∃ x, Pass allow D x ∧ (∀ i ∈ S, admits E z lists i x) ∧ (∀ c ∈ Q, pred c x) := by
  obtain ⟨d,V,inj,cap,contains,rep⟩ := project L
  obtain ⟨S,size,clear,small⟩ := compress rank few lists light V inj cap
  obtain ⟨D,costD,exactAt⟩ := attach_parities ok S size z
  have witness : ∀ x ∈ survivors V E z lists S, ∃ c, ¬pred c x := by
    intro x hx
    obtain ⟨y,rfl⟩ := rep x (mem_filter.mp hx).2.1
    exact not_forall.mp (fun all => fails ⟨y,all⟩)
  obtain ⟨U,Q,costU,costQ,dead⟩ := attach_predicates ok arity _ small witness
  refine ⟨D ∪ U,S,Q,(card_union_le _ _).trans (Nat.add_le_add costD costU),
    size,costQ,clear,?_⟩
  rintro ⟨x,pass,admitted,tests⟩
  refine dead x (pass.mono subset_union_right) ?_ tests
  refine mem_filter.mpr ⟨mem_univ _,contains _,?_⟩
  intro i hi
  unfold admits
  rw [← exactAt x (pass.mono subset_union_left) i hi]
  exact admitted i hi

end Direct.Parity
