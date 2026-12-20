import Paths

/-! A row permutation without returns in its first half is a single cycle. -/

namespace Balance.Rotation
open Finset Function
variable {n : ℕ}

def Long (T : Equiv.Perm (Fin n)) : Prop :=
  ∀ k i, 2*(k+1) ≤ n → T^[k+1] i ≠ i

lemma meet (T : Equiv.Perm (Fin n)) (h : Long T) (i j : Fin n) :
    ∃ a b : ℕ, 2*a ≤ n ∧ 2*b ≤ n ∧ T^[a] i = T^[b] j := by
  let S := range (n/2+1)
  let A (v : Fin n) := S.image (fun k => T^[k] v)
  have card (v : Fin n) : (A v).card = n/2+1 := by
    unfold A
    rw [card_image_of_injOn]
    · exact card_range _
    intro a ha b hb e
    simp only [S, mem_coe, mem_range] at ha hb
    exact no_return T h v a b e (by omega) (by omega)
  have hu := card_le_univ (A i ∪ A j)
  rw [Fintype.card_fin] at hu
  have he := card_union_add_card_inter (A i) (A j)
  rw [card i,card j] at he
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (A i ∩ A j).card by omega)
  obtain ⟨hi,hj⟩ := mem_inter.mp hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hj
  simp only [S,mem_range] at ha hb
  exact ⟨a,b,by omega,by omega,hb'.symm⟩

lemma return_le (T : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ T^[k] i = i := by
  let f (j : Fin (n+1)) := T^[j.val] i
  have h : ¬ Function.Injective f := by
    intro hi
    have := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega
  have coll : ∃ x y : Fin (n+1), f x = f y ∧ x ≠ y := by
    by_contra he
    apply h
    intro a b e
    by_contra ne
    exact he ⟨a,b,e,ne⟩
  have step (x y : Fin (n+1)) (hc : f x = f y) (hl : x.val < y.val) :
      0 < y.val-x.val ∧ y.val-x.val ≤ n ∧ T^[y.val-x.val] i = i := by
    refine ⟨by omega,by omega, (T.injective.iterate x.val) ?_⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le hl.le]
    exact hc.symm
  obtain ⟨x,y,hc,hne⟩ := coll
  by_cases e : x.val < y.val
  · exact ⟨_,step x y hc e⟩
  · exact ⟨_,step y x hc.symm (by omega)⟩

def orbit (T : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin n) := T^[j.val] i

theorem cycle (T : Equiv.Perm (Fin n)) (h : Long T) (i : Fin n) :
    Function.Bijective (orbit T i) := by
  apply Finite.surjective_iff_bijective.mp
  intro j
  obtain ⟨a,b,ha,hb,he⟩ := meet T h i j
  have hn := i.isLt
  by_cases e : b ≤ a
  · refine ⟨⟨a-b,by omega⟩,(T.injective.iterate b) ?_⟩
    change T^[b] (T^[a-b] i) = T^[b] j
    rw [← iterate_add_apply,Nat.add_sub_of_le e,he]
  · obtain ⟨k,hp,hk,he'⟩ := return_le T i
    have hs : n < 2*k := by
      by_contra hle
      apply h (k-1) i (by omega)
      rw [Nat.sub_add_cancel hp,he']
    refine ⟨⟨k+a-b,by omega⟩,(T.injective.iterate b) ?_⟩
    change T^[b] (T^[k+a-b] i) = T^[b] j
    rw [← iterate_add_apply, Nat.add_sub_of_le (show b ≤ k+a by omega),
      Nat.add_comm k a, iterate_add_apply,he',he]

theorem lap (T : Equiv.Perm (Fin n)) (h : Long T) (i : Fin n) : T^[n] i = i := by
  obtain ⟨k,hp,hk,he⟩ := return_le T i
  by_cases e : k = n
  · rwa [e] at he
  · have hc := (cycle T h i).injective
    have eq := @hc ⟨k,by omega⟩ ⟨0,by omega⟩ he
    have := congrArg Fin.val eq
    dsimp at this
    omega
lemma lap_inv (T : Equiv.Perm (Fin n)) (h : Long T) (i : Fin n)
    {k : ℕ} (hk : k ≤ n) : T^[n-k] i = T.symm^[k] i := by
  apply T.injective.iterate k
  rw [inv_iterate,←iterate_add_apply,Nat.add_sub_of_le hk,lap T h]

lemma orbit_unique (T : Equiv.Perm (Fin n)) (h : Long T) (i : Fin n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (he : T^[a] i = T^[b] i) : a = b := by
  exact congrArg Fin.val ((cycle T h i).injective (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) he)

variable [NeZero n]

def profile (P : Layout n) (T : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :=
  entry P (T^[k] i) i

lemma advance_long (P : Layout n) (hn : 1 < n)
    (h : Stable P) (g : Stable (rotate P 1 hn.le)) : Long (advance P hn.le) := by
  intro k i hk he
  have hl := cycle_length P hn (by omega) h g k i he
  omega

lemma diff_profile (P : Layout n) (T : Equiv.Perm (Fin n)) (h : Long T) (i : Fin n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hn : a ≠ b) : profile P T i a ≠ profile P T i b := by
  intro e
  unfold profile entry rank at e
  have eq : P.pos (T^[a] i) (atZero P i) = P.pos (T^[b] i) (atZero P i) :=
    Fin.ext (by omega)
  exact hn (orbit_unique T h i ha hb ((P.col _).injective eq))

lemma cone (P : Layout n) (hn : 1 < n)
    (h : Stable P) (g : Stable (rotate P 1 hn.le))
    (i : Fin n) (k : ℕ) (hk : k < n) :
    2*(k:ℤ)-n ≤ profile P (advance P hn.le) i k ∧
    profile P (advance P hn.le) i k ≤ if k = 0 then 0 else 2*(k:ℤ)-1 := by
  let T := advance P hn.le
  have hb := index_entry P (T^[k] i) i
  change 0 ≤ profile P T i k ∧ profile P T i k < n at hb
  change 2*(k:ℤ)-n ≤ profile P T i k ∧
    profile P T i k ≤ if k = 0 then 0 else 2*(k:ℤ)-1
  by_cases h0 : k = 0
  · subst k
    have hz : profile P T i 0 = 0 := (zero_iff P i _).mpr rfl
    rw [if_pos rfl,hz]; omega
  rw [if_neg h0]
  by_cases h1 : 2*k ≤ n
  · have hf := (forward P hn h g (k-1) i (by omega)).2
    change profile P T i (k-1+1) ≤ 2*(↑(k-1):ℤ)+1 at hf
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hf
    omega
  · have he := backward P hn h g (n-k-1) i (by omega)
    change (n:ℤ)-2*((↑(n-k-1):ℤ)+1) ≤ entry P (T.symm^[n-k-1+1] i) i at he
    rw [show n-k-1+1=n-k by omega, ← lap_inv T (advance_long P hn h g) i
      (Nat.sub_le n k), Nat.sub_sub_self hk.le] at he
    unfold profile at hb ⊢
    omega

end Balance.Rotation
