import Sharp.Family
import Sharp.Rank
import Sharp.Effective

/-!
# The prime-field bound for an irredundant hyperplane cover

In the essential quotient the normals distinguish points. This
version estimates its cardinality directly, without a choice of
coordinates in the original ambient space.
-/
namespace AJT.Weights.Path.Sharp
open Finset
variable {p : ℕ} [Fact p.Prime]
  {X I : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X] [Fintype I]

omit [Fintype I] in
lemma select_size [DecidableEq I] (L : I → X →ₗ[ZMod p] ZMod p) (S : Finset I)
    (sep : ∀ x, (∀ i ∈ S, L i x = 0) → x = 0)
    (du : ∀ j ∈ S, ∃ y, ∀ i ∈ S, L i y = (if i=j then 1 else 0)) :
    Fintype.card X = p ^ Fintype.card (↥S) := by
  let v (x : X) (i : ↥S) := L i x
  have inj : Function.Injective v := by
    intro x y e
    apply sub_eq_zero.mp
    apply sep
    intro i hi
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
  choose u hu using fun j : ↥S => du j.val j.property
  have sur : Function.Surjective v := by
    intro f
    refine ⟨∑ j, f j • u j,?_⟩
    funext i
    simp only [v,map_sum,map_smul,smul_eq_mul,fun j => hu j i.val i.property,
      Subtype.val_inj,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq]
  simpa only [Fintype.card_fun,ZMod.card] using
    Fintype.card_congr (Equiv.ofBijective v ⟨inj,sur⟩)

private lemma twice (hp : 3 ≤ p)
    (L : Option (Option I) → X →ₗ[ZMod p] ZMod p) (bad : Option (Option I) → ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    Fintype.card X ≤ 3 ^ Fintype.card I := by
  classical
  let M (i : Option I) := L (some i)
  obtain ⟨S,hs,du⟩ := select M (after_drop L bad sep cover priv)
  rw [select_size M S hs du]
  have dec (j : ↥S) : ∃ y : X, ∀ i : Option I,
      M i y = (if i = j.val then 1 else 0) ∨ (∀ k : ↥S, i ≠ k.val) := by
    obtain ⟨y,hy⟩ := du j j.property
    refine ⟨y,fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact Or.inl (hy _ hi)
    exact Or.inr (fun k h => hi (h.symm ▸ k.property))
  obtain ⟨hit,last⟩ := hit_pair hp L bad cover priv
  let h := p/2
  have odd := (Fact.out : Nat.Prime p).eq_two_or_odd.resolve_left (by omega)
  have hh : 1 ≤ h := by unfold h; omega
  obtain ⟨n,frames⟩ := family (p:=p) (h:=h) (by unfold h; omega) hh
  apply remove_error (n:=n)
  intro r hr
  haveI : Nonempty (D h) := ⟨.inl ⟨0,hh⟩⟩
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  haveI : Nonempty (Fin (r+n) × Slot h) :=
    ⟨⟨⟨0,by omega⟩, .inl (.inl ⟨0,hh⟩)⟩⟩
  obtain ⟨F⟩ := frames r hr
  have q := F.count_rest M hit last (fun j : ↥S => j.val) dec Subtype.val_injective
  rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,
    slot_ratio,mul_comm (Fintype.card (D h)) r,mul_comm (r+n),mul_right_comm 3,
    mul_pow r,← mul_assoc,mul_pow (3*(r+n)),mul_pow 3] at q
  exact Nat.le_of_mul_le_mul_right q (pow_pos Fintype.card_pos _)

theorem hyperplanes (hp : 3 ≤ p)
    (L : I → X →ₗ[ZMod p] ZMod p) (bad : I → ZMod p)
    (sep : ∀ x, (∀ i, L i x = 0) → x = 0)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i) :
    Fintype.card X ≤ 3 ^ (Fintype.card I - 2) := by
  classical
  by_cases two : 2 ≤ Fintype.card I
  · haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
    obtain ⟨k,_⟩ := cover 0
    obtain ⟨l,ne⟩ := exists_ne k
    let a := (⟨l,ne⟩ : {i : I // i ≠ k})
    let E := Equiv.optionSubtypeNe k
    let F := Equiv.optionSubtypeNe a
    let e := (Equiv.optionCongr F).trans E
    have sz := Fintype.card_congr e
    rw [Fintype.card_option,Fintype.card_option] at sz
    rw [← sz,show ∀ n : ℕ, n+1+1-2=n from fun _ => by omega]
    refine twice hp (fun i => L (e i)) (fun i => bad (e i)) ?_ ?_ ?_
    · intro x h
      exact sep x (fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact h j)
    · intro x
      obtain ⟨i,t⟩ := cover x
      exact ⟨e.symm i,by simpa using t⟩
    intro i
    obtain ⟨y,h,q⟩ := priv (e i)
    exact ⟨y,h,fun j ne => q _ (e.injective.ne ne)⟩
  obtain ⟨i,_⟩ := cover 0
  have same (j : I) : j = i := by
    by_contra ne
    exact two (Fintype.one_lt_card_iff_nontrivial.mpr ⟨j,i,ne⟩)
  have flat (x : X) (j : I) : L j x = bad j := by
    obtain ⟨k,h⟩ := cover x
    exact (show k=j from (same k).trans (same j).symm) ▸ h
  haveI : Subsingleton X := ⟨fun x y => sub_eq_zero.mp (sep _ (fun j => by
    rw [map_sub,flat,flat,sub_self]))⟩
  rw [Fintype.card_eq_one_iff.mpr ⟨0,fun x => Subsingleton.elim _ _⟩]
  change 0 < 3 ^ (Fintype.card I - 2)
  positivity

#print axioms hyperplanes
end AJT.Weights.Path.Sharp
