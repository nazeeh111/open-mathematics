import Sharp.Price
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Max
import Generic.LocalPaths

/-!
# Irredundant coset covers and the subgroups they define
-/
namespace AJT.Cosets
open Finset
variable {G I : Type} [AddCommGroup G]

def Irred (P : I → G → Prop) : Prop :=
  (∀ x, ∃ i, P i x) ∧ (∀ i, ∃ x, P i x ∧ ∀ j, j ≠ i → ¬ P j x)

def InCoset (H : I → AddSubgroup G) (a : I → G) (i : I) (x : G) : Prop :=
  x - a i ∈ H i

abbrev Cover (H : I → AddSubgroup G) (a : I → G) := Irred (InCoset H a)

def Core (H : I → AddSubgroup G) : AddSubgroup G := ⨅ i, H i

lemma mem_core {H : I → AddSubgroup G} {x : G} :
    x ∈ Core H ↔ ∀ i, x ∈ H i := AddSubgroup.mem_iInf

lemma translate {H : AddSubgroup G} {x y a : G} (hy : y ∈ H) :
    x + y - a ∈ H ↔ x - a ∈ H := by
  rw [show x+y-a=x-a+y by abel]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using H.sub_mem h hy
  · exact fun h => H.add_mem h hy

/-- Deleting any one subgroup leaves the same intersection. -/
lemma keep {H : I → AddSubgroup G} {a : I → G} (cov : Cover H a)
    (i : I) {u : G} (mem : ∀ j, j ≠ i → u ∈ H j) : u ∈ Core H := by
  obtain ⟨x,hx,privatePt⟩ := cov.2 i
  obtain ⟨j,hj⟩ := cov.1 (x+u)
  have e : j=i := by
    by_contra ne
    exact privatePt j ne ((translate (mem j ne)).mp hj)
  subst j
  apply mem_core.mpr
  intro j
  by_cases k : j=i
  · subst j
    have q := (H i).sub_mem hj hx
    rwa [show x+u-a i-(x-a i) = u by abel] at q
  exact mem j k

omit [AddCommGroup G] in
lemma minimal [Fintype I] (P : I → G → Prop) (cov : ∀ x, ∃ i, P i x) :
    ∃ S : Finset I, Irred (fun (i : ↥S) => P i.val) := by
  classical
  let Q (s : Finset I) := ∀ x, ∃ i ∈ s, P i x
  let T := univ.filter Q
  have all : univ ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun x => ?_⟩
    obtain ⟨i,h⟩ := cov x
    exact ⟨i,mem_univ _,h⟩
  obtain ⟨S,hs,low⟩ := T.exists_min_image Finset.card ⟨_,all⟩
  have good : Q S := (mem_filter.mp hs).2
  refine ⟨S,fun x => ?_,fun j => ?_⟩
  · obtain ⟨i,hi,h⟩ := good x
    exact ⟨⟨i,hi⟩,h⟩
  have bad : ¬ Q (S.erase j.val) := by
    intro h
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem j.property))
      (low _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  unfold Q at bad
  obtain ⟨x,nx⟩ := not_forall.mp bad
  have hx (k : I) (hk : k ∈ S.erase j.val) : ¬ P k x := fun e => nx ⟨k,hk,e⟩
  obtain ⟨i,hi,h⟩ := good x
  have e : i=j.val := by
    by_contra ne
    exact hx i (mem_erase.mpr ⟨ne,hi⟩) h
  refine ⟨x,show P j.val x by rw [← e]; exact h,?_⟩
  exact fun k ne => hx k.val (mem_erase.mpr ⟨fun p => ne (Subtype.ext p),k.property⟩)

lemma proper [Fintype I] {H : I → AddSubgroup G} {a : I → G} (cov : Cover H a)
    (size : 2 ≤ Fintype.card I) (i : I) : H i ≠ ⊤ := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp size
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨x,_,miss⟩ := cov.2 j
  intro e
  exact miss i ne.symm (show x - a i ∈ H i by rw [e]; trivial)

lemma at_least_two [Fintype I] {H : I → AddSubgroup G} {a : I → G}
    (cov : ∀ x, ∃ i, InCoset H a i x) (pr : ∀ i, H i ≠ ⊤) :
    2 ≤ Fintype.card I := by
  obtain ⟨i,_⟩ := cov 0
  obtain ⟨v,hv⟩ := not_forall.mp (mt (AddSubgroup.eq_top_iff' (H i)).mpr (pr i))
  obtain ⟨j,h⟩ := cov (v + a i)
  have ne : i ≠ j := by
    intro e
    subst j
    unfold InCoset at h
    rw [add_sub_cancel_right] at h
    exact hv h
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,ne⟩

def Estimate [Fintype I] (H : I → AddSubgroup G) : Prop :=
  Nat.card G ≤ price (Fintype.card I) * Nat.card (Core H)

def Below (n : ℕ) : Prop :=
  ∀ {G I : Type} [AddCommGroup G] [Finite G] [Fintype I],
    Fintype.card I < n → ∀ H : I → AddSubgroup G, ∀ a : I → G, Cover H a → Estimate H

end AJT.Cosets

/-!
# Restricting a coset cover to a translate of a subgroup
-/

namespace AJT.Cosets
open Finset

variable {G I : Type} [AddCommGroup G]

lemma size_le {A B : Type} [Finite A] [Finite B] (f : A → B) (h : Function.Injective f) :
    Nat.card A ≤ Nat.card B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f h

lemma sub_le [Finite G] {A B : AddSubgroup G} (le : A ≤ B) :
    Nat.card A ≤ Nat.card B :=
  size_le (fun x : A => (⟨x.val,le x.property⟩ : B))
    (fun _ _ h => Subtype.ext (congrArg (fun y : B => y.val) h))

/-- An irredundant subcover on a slice can be translated back to the subgroup. -/
lemma slice_step [Finite G] {n : ℕ} (strong : Below n)
    (B : AddSubgroup G) (H : I → AddSubgroup G) (a : I → G) (y : G)
    (F : Finset I) (lt : F.card < n)
    (cov : Irred (fun (i : ↥F) (x : B) => InCoset H a i.val (y + x.val))) :
    Nat.card B ≤ price F.card * Nat.card (B ⊓ Core (fun i : ↥F => H i.val) : AddSubgroup G) := by
  classical
  let L (i : ↥F) := (H i.val).comap B.subtype
  choose t ht using cov.2
  have e (i : ↥F) (x : B) :
      InCoset L t i x ↔ InCoset H a i.val (y+x.val) := by
    have hm : y + (t i).val - a i.val ∈ H i.val := (ht i).1
    change x.val - (t i).val ∈ H i.val ↔ y + x.val - a i.val ∈ H i.val
    constructor
    · intro h
      rw [show y + x.val - a i.val = x.val - (t i).val + (y + (t i).val - a i.val) by abel]
      exact (H i.val).add_mem h hm
    intro h
    rw [show x.val - (t i).val = (y + x.val - a i.val) - (y + (t i).val - a i.val) by abel]
    exact (H i.val).sub_mem h hm
  have translated : Cover L t := by
    constructor
    · intro x
      obtain ⟨i,h⟩ := cov.1 x
      exact ⟨i,(e i x).mpr h⟩
    intro i
    exact ⟨t i,(e i _).mpr (ht i).1,fun j ne h => (ht i).2 j ne ((e j _).mp h)⟩
  have lt' : Fintype.card (↥F) < n := by simpa using lt
  have b := strong lt' L t translated
  unfold Estimate at b
  rw [Fintype.card_coe] at b
  apply b.trans
  apply Nat.mul_le_mul_left
  let D := B ⊓ Core (fun i : ↥F => H i.val)
  have h (x : Core L) : x.val.val ∈ D :=
    ⟨x.val.property,mem_core.mpr (fun i => mem_core.mp x.property i)⟩
  exact size_le (fun x : Core L => (⟨x.val.val,h x⟩ : D))
    (fun _ _ ht => Subtype.ext (Subtype.ext (congrArg (fun y : D => y.val) ht)))

/-- Products of the losses are controlled by the number of unmarked labels. -/
lemma budget [Finite G] [Fintype I] {n : ℕ} (strong : Below n)
    {H : I → AddSubgroup G} {a : I → G} (cov : Cover H a)
    (S : Finset I) (small : S.card < n) (B : AddSubgroup G)
    (clean : ∀ i, i ∉ S → B ≤ H i) :
    Nat.card B ≤ price S.card * Nat.card (Core H) := by
  classical
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    by_cases done : ∀ i, B ≤ H i
    · have le : B ≤ Core H := fun x h => mem_core.mpr (fun i => done i h)
      have cost : 1 ≤ price S.card := price_pos _
      exact (sub_le le).trans (by simpa using Nat.mul_le_mul_right (Nat.card (Core H)) cost)
    obtain ⟨i,miss⟩ := not_forall.mp done
    obtain ⟨y,hi,privatePt⟩ := cov.2 i
    let P (j : I) (x : B) := InCoset H a j (y+x.val)
    obtain ⟨F,sub⟩ := minimal P (fun x => cov.1 (y+x.val))
    have chosen : i ∈ F := by
      obtain ⟨j,hj⟩ := sub.1 0
      have h : InCoset H a j.val y := by simpa [P] using hj
      have e : j.val=i := by by_contra ne; exact privatePt _ ne h
      exact e ▸ j.property
    have properSub (j : ↥F) : ¬ B ≤ H j.val := by
      intro all
      by_cases eq : j.val = i
      · exact miss (eq ▸ all)
      obtain ⟨x,h,_⟩ := sub.2 j
      exact privatePt j.val eq ((translate (H := H j.val) (all x.property)).mp h)
    have fs : F ⊆ S := by
      intro k hk
      by_contra h
      exact properSub ⟨k,hk⟩ (clean k h)
    have pos : 0 < F.card := card_pos.mpr ⟨i,chosen⟩
    let D := B ⊓ Core (fun j : ↥F => H j.val)
    have step : Nat.card B ≤ price F.card * Nat.card D :=
      slice_step strong B H a y F ((card_le_card fs).trans_lt small) sub
    have rest : S \ F ⊂ S := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h (fs chosen))).2 chosen
    have clean' (k : I) (hk : k ∉ S \ F) : D ≤ H k := by
      by_cases ef : k ∈ F
      · exact fun x h => mem_core.mp h.2 ⟨k,ef⟩
      have out : k ∉ S := fun h => hk (mem_sdiff.mpr ⟨h,ef⟩)
      exact fun x h => clean k out h.1
    have nextBound := ih (S \ F) rest ((card_lt_card rest).trans small) D clean'
    apply step.trans
    apply (Nat.mul_le_mul_left _ nextBound).trans
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    apply combine
    rw [card_sdiff fs]
    have le := card_le_card fs
    omega

#print axioms budget
end AJT.Cosets

/-!
# Prime quotients and irredundancy
-/

namespace AJT.Cosets
open Finset
variable {G I : Type} [AddCommGroup G]

def PrimeKernel (H : AddSubgroup G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ f : G →+ ZMod p, ∀ x, x ∈ H ↔ f x = 0

lemma has_prime [Finite G] (H : AddSubgroup G) (pr : H ≠ ⊤) :
    ∃ K : AddSubgroup G, H ≤ K ∧ K ≠ ⊤ ∧ PrimeKernel K := by
  classical
  haveI fin : Finite (AddSubgroup G) :=
    Finite.of_injective (fun K : AddSubgroup G => (K : Set G)) SetLike.coe_injective
  obtain ⟨K,co,hk⟩ := (eq_top_or_exists_le_coatom H).resolve_left pr
  let q := QuotientAddGroup.mk' K
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective K
  have z (x : G) : q x = 0 ↔ x ∈ K := QuotientAddGroup.eq_zero_iff x
  haveI : Nontrivial (G ⧸ K) := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt (AddSubgroup.eq_top_iff' K).mpr co.1)
    exact ⟨q x,0,fun h => hx ((z x).mp h)⟩
  haveI : IsSimpleAddGroup (G ⧸ K) := by
    refine ⟨fun B _ => ?_⟩
    have le : K ≤ B.comap q := by
      intro x h
      change q x ∈ B
      rw [(z x).mpr h]
      exact B.zero_mem
    rcases le.eq_or_lt with e|e
    · left
      apply le_bot_iff.mp
      intro u hu
      obtain ⟨x,rfl⟩ := hq u
      exact (z x).mpr (e.symm ▸ (show x ∈ B.comap q from hu))
    right
    apply (AddSubgroup.eq_top_iff' _).mpr
    intro u
    obtain ⟨x,rfl⟩ := hq u
    change x ∈ B.comap q
    rw [co.2 _ e]
    trivial
  have hp : (Nat.card (G ⧸ K)).Prime := IsSimpleAddGroup.prime_card
  let f := (zmodAddCyclicAddEquiv (G := G ⧸ K) inferInstance).symm
  refine ⟨K,hk,co.1,_,hp,f.toAddMonoidHom.comp q,fun x => ?_⟩
  change x ∈ K ↔ f (q x) = 0
  rw [← z x,← map_zero f, f.injective.eq_iff]

/-- For a chosen prime, the multiplier acts as the identity in that
characteristic and vanishes at each other prime in the list. -/
private lemma isolate [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime) (i : I) :
    ∃ n : ℕ, ∀ k, (n : ZMod (p k)) = if p k = p i then 1 else 0 := by
  classical
  let b (k : I) := if p k = p i then 1 else p k
  let D := ∏ k, b k
  haveI : Fact (p i).Prime := ⟨hp i⟩
  have hd : (D : ZMod (p i)) ≠ 0 := by
    unfold D
    rw [Nat.cast_prod]
    apply prod_ne_zero_iff.mpr
    intro k _
    by_cases e : p k = p i
    · simp [b,e]
    have h : ¬ p i ∣ p k := fun d => e ((Nat.prime_dvd_prime_iff_eq (hp i) (hp k)).mp d).symm
    intro hz
    apply h
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd (p k) (p i)).mp
    simpa only [b,if_neg e] using hz
  refine ⟨D * ((D : ZMod (p i))⁻¹).val,?_⟩
  intro k
  split
  next eq =>
    rw [eq,Nat.cast_mul,ZMod.natCast_zmod_val,mul_inv_cancel₀ hd]
  next eq =>
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr
    apply dvd_mul_of_dvd_left
    have h : b k ∣ D := dvd_prod_of_mem b (mem_univ k)
    simpa [b,eq] using h

lemma one_prime [Fintype I] {H : I → AddSubgroup G} {a : I → G} (cov : Cover H a)
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (f : ∀ i, G →+ ZMod (p i))
    (ker : ∀ i x, x ∈ H i ↔ f i x = 0) (i j : I) : p i = p j := by
  by_contra diff
  obtain ⟨x,_,hx⟩ := cov.2 i
  obtain ⟨y,_,hy⟩ := cov.2 j
  obtain ⟨n,hn⟩ := isolate p hp i
  obtain ⟨k,hk⟩ := cov.1 (x + n • (y-x))
  have h := (ker k _).mp hk
  rw [map_sub,map_add,map_nsmul,nsmul_eq_mul,hn,map_sub] at h
  by_cases e : p k = p i
  · refine hy k (fun r => diff (e.symm.trans (congrArg p r))) ((ker k _).mpr ?_)
    rw [map_sub]
    rw [if_pos e,one_mul,show f k x + (f k y - f k x) = f k y by abel] at h
    exact h
  refine hx k (fun r => e (congrArg p r)) ((ker k _).mpr ?_)
  rw [map_sub]
  simpa only [if_neg e,zero_mul,add_zero] using h

end AJT.Cosets

/-!
# The induction on the number of cosets
-/

namespace AJT.Cosets
open Finset

def PrimeEstimate : Prop :=
  ∀ {G I : Type} [AddCommGroup G] [Finite G] [Fintype I],
   ∀ H : I → AddSubgroup G, ∀ a : I → G, Cover H a →
     2 ≤ Fintype.card I → (∀ i, PrimeKernel (H i)) → Estimate H

variable {G I : Type} [AddCommGroup G] [Finite G] [Fintype I]

lemma of_small {H : I → AddSubgroup G} {a : I → G} (cov : Cover H a)
    (le : Fintype.card I ≤ 1) : Estimate H := by
  have all : ∀ x : G, x ∈ Core H := by
    intro x
    apply mem_core.mpr
    intro i
    obtain ⟨j,h⟩ := cov.1 (x+a i)
    have eq : j=i := by
      by_contra ne
      exact (not_lt.mpr le) (Fintype.one_lt_card_iff_nontrivial.mpr ⟨j,i,ne⟩)
    subst j
    unfold InCoset at h
    rwa [add_sub_cancel_right] at h
  unfold Estimate
  rw [price_small le,one_mul]
  exact size_le (fun x => (⟨x,all x⟩ : Core H)) (fun _ _ e => congrArg (fun z : Core H => z.val) e)

lemma cover_step (base : PrimeEstimate) (strong : Below (Fintype.card I))
    (H : I → AddSubgroup G) (a : I → G) (cov : Cover H a) : Estimate H := by
  classical
  by_cases small : Fintype.card I ≤ 1
  · exact of_small cov small
  have size : 2 ≤ Fintype.card I := by omega
  let bad (L : I → AddSubgroup G) := (univ.filter (fun i => ¬ PrimeKernel (L i)))
  suffices aux : ∀ m : ℕ, ∀ L : I → AddSubgroup G, Cover L a → (bad L).card ≤ m →
      Estimate L from aux _ H cov le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L c cnt
    by_cases all : ∀ i, PrimeKernel (L i)
    · exact base L a c size all
    obtain ⟨i,np⟩ := not_forall.mp all
    obtain ⟨K,hK,kpr,prime⟩ := has_prime (L i) (proper c size i)
    let M (j : I) := if j=i then K else L j
    have eq (j : I) (ne : j ≠ i) : M j = L j := if_neg ne
    have up (j : I) : L j ≤ M j := by
      by_cases e : j=i
      · subst j; simpa only [M,if_true] using hK
      rw [eq _ e]
    have coreEq : Core M = Core L := by
      apply le_antisymm
      · exact fun x h => keep c i (fun j ne => by rw [← eq j ne]; exact mem_core.mp h j)
      exact fun x h => mem_core.mpr (fun j => up j (mem_core.mp h j))
    have cover : ∀ x, ∃ j, InCoset M a j x := by
      intro x
      obtain ⟨j,h⟩ := c.1 x
      exact ⟨j,up j h⟩
    have less : (bad M).card < m := by
      apply lt_of_lt_of_le _ cnt
      apply card_lt_card
      have pm : PrimeKernel (M i) := by simpa [M] using prime
      constructor
      · intro j hj
        have n := (mem_filter.mp hj).2
        by_cases e : j=i
        · subst j; exact (n pm).elim
        rw [eq _ e] at n
        exact mem_filter.mpr ⟨mem_univ _,n⟩
      intro h
      exact (mem_filter.mp (h (show i ∈ bad L from mem_filter.mpr ⟨mem_univ _,np⟩))).2 pm
    by_cases irr : Cover M a
    · have r := ih _ less M irr le_rfl
      unfold Estimate at r ⊢
      rwa [coreEq] at r
    obtain ⟨F,f⟩ := minimal (InCoset M a) cover
    have fi : i ∈ F := by
      obtain ⟨y,_,mss⟩ := c.2 i
      obtain ⟨j,h⟩ := f.1 y
      by_contra no
      have ne : j.val ≠ i := fun e => no (e ▸ j.property)
      unfold InCoset at h
      rw [eq _ ne] at h
      exact mss _ ne h
    have smaller : F.card < Fintype.card I := by
      apply lt_of_le_of_ne (card_le_univ F)
      intro e
      have allF := eq_univ_of_card F e
      apply irr
      refine ⟨cover,fun j => ?_⟩
      have jF : j ∈ F := by simp [allF]
      obtain ⟨y,h,mss⟩ := f.2 ⟨j,jF⟩
      refine ⟨y,h,fun k ne => ?_⟩
      have kF : k ∈ F := by simp [allF]
      exact mss ⟨k,kF⟩ (fun e => ne (congrArg Subtype.val e))
    let T (j : ↥F) := M j.val
    let z (j : ↥F) := a j.val
    have sub : Cover T z := f
    have two : 2 ≤ F.card := by
      rw [← Fintype.card_coe]
      apply at_least_two sub.1
      intro j
      by_cases e : j.val=i
      · simpa [T,M,e] using kpr
      unfold T
      rw [eq _ e]
      exact proper c size _
    have sz : Fintype.card (↥F) < Fintype.card I := by simpa using smaller
    have r := strong sz T z sub
    unfold Estimate at r
    rw [Fintype.card_coe] at r
    let S := univ \ F.erase i
    have sc : S.card = Fintype.card I - (F.card-1) := by
      unfold S
      rw [card_sdiff (subset_univ _),
        card_erase_of_mem fi,card_univ]
    have cl (j : I) (out : j ∉ S) : Core T ≤ L j := by
      have e : j ∈ F.erase i := by
        by_contra h
        exact out (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      obtain ⟨ne,mem⟩ := mem_erase.mp e
      intro x hx
      rw [← eq j ne]
      exact mem_core.mp hx ⟨j,mem⟩
    have b := budget strong c S (by omega) (Core T) cl
    unfold Estimate
    apply r.trans
    apply (Nat.mul_le_mul_left _ b).trans
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    apply combine
    omega

theorem of_prime_case (base : PrimeEstimate) (H : I → AddSubgroup G) (a : I → G)
    (cov : Cover H a) : Estimate H := by
  have all (n : ℕ) : Below n := by
    induction n with
    | zero =>
      intro G' I' _ _ _ lt
      exact False.elim (Nat.not_lt_zero _ lt)
    | succ n ih =>
      intro G' I' _ _ _ lt H' a' c
      by_cases e : Fintype.card I' = n
      · exact cover_step base (by rw [e]; exact ih) H' a' c
      exact ih (by omega) H' a' c
  exact all (Fintype.card I+1) (Nat.lt_succ_self _) H a cov

#print axioms of_prime_case
end AJT.Cosets
