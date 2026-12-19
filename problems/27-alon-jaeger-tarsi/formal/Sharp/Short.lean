import Generic.LocalPaths

/-!
# At least three excess labels in large irredundant covers

If exactly two labels remain outside a basis of normals, their
affine equations cover a translate of a two-element grid. Mixed
differences on squares force the number of basis elements to be
at most two.
-/
namespace AJT.Weights.Path.Sharp
open Finset
variable {p : ℕ} [Fact p.Prime] {X I : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Fintype I]

private lemma impossible {J : Type} [Fintype J] (A B : J → ZMod p)
    (two : (2 : ZMod p) ≠ 0) (size : 3 ≤ Fintype.card J)
    (active : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    (left : ∃ i, A i ≠ 0) (right : ∃ i, B i ≠ 0)
    (mix : ∀ i j, i ≠ j → A i * B j + A j * B i = 0) : False := by
  have ae (i : J) : A i ≠ 0 := by
    intro z
    have b := (active i).resolve_left (not_not.mpr z)
    obtain ⟨j,n⟩ := left
    have h := mix i j (fun e => n (e ▸ z))
    rw [z,zero_mul,zero_add] at h
    exact mul_ne_zero n b h
  have be (i : J) : B i ≠ 0 := by
    intro z
    obtain ⟨j,n⟩ := right
    have h := mix i j (fun e => n (e ▸ z))
    rw [z,mul_zero,add_zero] at h
    exact mul_ne_zero (ae i) n h
  let e := (Fintype.equivFin J).symm
  let i := e ⟨0,by omega⟩
  let j := e ⟨1,by omega⟩
  let k := e ⟨2,by omega⟩
  have a := mix i j (e.injective.ne (by intro q; have := congrArg Fin.val q; simp at this))
  have b := mix i k (e.injective.ne (by intro q; have := congrArg Fin.val q; simp at this))
  have c := mix j k (e.injective.ne (by intro q; have := congrArg Fin.val q; simp at this))
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero two (ae i)) (be j)) (be k)
  linear_combination B k * a + B j * b - B i * c

lemma excess_two [DecidableEq I] (L : I → X →ₗ[ZMod p] ZMod p) (bad : I → ZMod p)
    (cover : ∀ y, ∃ i, L i y = bad i)
    (priv : ∀ j, ∃ y, L j y = bad j ∧ ∀ i, i ≠ j → L i y ≠ bad i)
    (S : Finset I) (sep : ∀ x, (∀ i ∈ S, L i x = 0) → x = 0)
    (du : ∀ j ∈ S, ∃ y, ∀ i ∈ S, L i y = (if i=j then 1 else 0))
    (two : (2 : ZMod p) ≠ 0) (large : 5 ≤ Fintype.card I)
    (sz : S.card = Fintype.card I-2) : False := by
  have cs : (univ \ S).card = 2 := by
    rw [card_sdiff (subset_univ _),card_univ]
    omega
  obtain ⟨l,r,lr,er⟩ := card_eq_two.mp cs
  have exc (i : I) (hi : i ∉ S) : i = l ∨ i = r := by
    have t := mem_sdiff.mpr ⟨mem_univ i,hi⟩
    simpa [er] using t
  choose y hy using fun i : ↥S => du i.val i.property
  have active (i : ↥S) : L l (y i) ≠ 0 ∨ L r (y i) ≠ 0 := by
    by_contra! z
    obtain ⟨x,h,m⟩ := priv i.val
    obtain ⟨k,g⟩ := cover (x+y i)
    rw [map_add] at g
    by_cases e : k=i.val
    · subst k
      rw [h,hy _ _ i.property,if_pos rfl] at g
      exact one_ne_zero (add_eq_left.mp g)
    have q : L k (y i) = 0 := by
      by_cases mem : k ∈ S
      · rw [hy _ _ mem,if_neg e]
      rcases exc k mem with t|t
      · exact t.symm ▸ z.1
      exact t.symm ▸ z.2
    rw [q,add_zero] at g
    exact m _ e g
  have used (k j : I) (ne : k ≠ j) : ∃ i, L k (y i) ≠ 0 := by
    by_contra! z
    have van (x : X) : L k x = 0 := by
      have exp : x = ∑ i : ↥S, L i.val x • y i := by
        apply sub_eq_zero.mp
        apply sep
        intro i hi
        let a := (⟨i,hi⟩ : ↥S)
        rw [map_sub,map_sum,sub_eq_zero,sum_eq_single a]
        · simp [a,hy _ _ hi]
        · intro t _ n
          have ni : i ≠ t.val := fun e => n (Subtype.ext e.symm)
          simp [hy _ _ hi,ni]
        simp
      rw [exp]
      simp [map_sum,z]
    obtain ⟨x,h,_⟩ := priv k
    obtain ⟨v,_,m⟩ := priv j
    exact m _ ne ((van v).trans ((van x).symm.trans h))
  have m : 3 ≤ Fintype.card (↥S) := by rw [Fintype.card_coe]; omega
  apply impossible (fun i => L l (y i)) (fun i => L r (y i)) two m active
    (used l r lr) (used r l lr.symm)
  intro i j ne
  let v := ∑ t : ↥S, (bad t.val+1) • y t
  have eval (k : I) (hk : k ∈ S) : L k v = bad k + 1 := by
    let a := (⟨k,hk⟩ : ↥S)
    rw [show v = ∑ t : ↥S, (bad t.val+1) • y t from rfl,map_sum,sum_eq_single a]
    · simp [a,hy _ _ hk]
    · intro t _ n
      have ni : k ≠ t.val := fun e => n (Subtype.ext e.symm)
      simp [hy _ _ hk,ni]
    simp
  have grid (s t : ZMod p) (hs : s=0 ∨ s=1) (ht : t=0 ∨ t=1) :
      (L l v+s*L l (y i)+t*L l (y j)-bad l) *
      (L r v+s*L r (y i)+t*L r (y j)-bad r) = 0 := by
    obtain ⟨k,h⟩ := cover (v+s • y i+t • y j)
    simp only [map_add,map_smul,smul_eq_mul] at h
    have out : k ∉ S := by
      intro hk
      rw [eval k hk,hy i k hk,hy j k hk] at h
      by_cases a : k=i.val
      · have b : k ≠ j.val := fun e => ne (Subtype.ext (a.symm.trans e))
        rw [if_pos a,if_neg b,mul_zero,add_zero,mul_one,add_assoc] at h
        have q := add_eq_left.mp h
        rcases hs with rfl|rfl
        · simp at q
        exact two (by simpa [one_add_one_eq_two] using q)
      rw [if_neg a,mul_zero,add_zero] at h
      by_cases b : k=j.val
      · rw [if_pos b,mul_one,add_assoc] at h
        have q := add_eq_left.mp h
        rcases ht with rfl|rfl
        · simp at q
        exact two (by simpa [one_add_one_eq_two] using q)
      rw [if_neg b,mul_zero,add_zero] at h
      exact one_ne_zero (add_eq_left.mp h)
    rcases exc k out with e|e
    · subst k; exact mul_eq_zero.mpr (.inl (sub_eq_zero.mpr h))
    subst k; exact mul_eq_zero.mpr (.inr (sub_eq_zero.mpr h))
  linear_combination grid 1 1 (.inr rfl) (.inr rfl) -
    grid 0 1 (.inl rfl) (.inr rfl) - grid 1 0 (.inr rfl) (.inl rfl) +
    grid 0 0 (.inl rfl) (.inl rfl)

#print axioms excess_two
end AJT.Weights.Path.Sharp
