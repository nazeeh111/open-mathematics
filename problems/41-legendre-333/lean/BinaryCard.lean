import Disagreements
import Mathlib.GroupTheory.Coset.Card

/-! Counting tools. Every finite subgroup here is counted directly. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 6000

section Counting
variable {U : Type} [AddCommGroup U]

theorem card_eq_pow {n : ℕ} (hc : Nat.card U = 2^n) (S : AddSubgroup U) :
    ∃ k ≤ n, Nat.card S = 2^k :=
  (Nat.dvd_prime_pow Nat.prime_two).mp (by rw [← hc]; exact S.card_addSubgroup_dvd_card)

theorem size_one (S : AddSubgroup U) :
    Nat.card S = 1 ↔ ∀ x ∈ S, x = (0 : U) := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs,_⟩ x hx
    exact congrArg Subtype.val (hs.elim (⟨x,hx⟩ : S) 0)
  · intro h
    refine ⟨⟨fun a b => Subtype.ext ?_⟩,⟨0⟩⟩
    exact (h a a.property).trans (h b b.property).symm

theorem card_image_ker (f : U →+ U) : Nat.card f.range * Nat.card f.ker = Nat.card U := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun z : f.range =>
    show ∃ x, f x = z.val from z.property)
  let h (x : U) : f.range := ⟨f x,x,rfl⟩
  have hz (x : U) : f (g (h x)) = f x := hg (h x)
  let k (x : U) : f.ker := ⟨x - g (h x),by
    change f (x-g (h x))=0
    rw [map_sub,hz,sub_self]⟩
  let pack := fun x : U => (h x, k x)
  let unpack := fun y : f.range × f.ker => g y.1 + y.2.val
  have right : Function.RightInverse unpack pack := by
    rintro ⟨y,z⟩
    have e : h (g y+z.val) = y := by
      apply Subtype.ext
      change f (g y + z.val) = y.val
      rw [map_add,hg,show f z.val=0 from z.property,add_zero]
    apply Prod.ext e
    apply Subtype.ext
    change g y+z.val-g (h (g y+z.val))=z.val
    rw [e,add_sub_cancel_left]
  have left : Function.LeftInverse unpack pack := by
    intro x
    change g (h x)+(x-g (h x))=x
    rw [add_comm, sub_add_cancel]
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.mk pack unpack left right).symm

omit [AddCommGroup U] in
theorem count_free {T : Type} [AddGroup T] [Fintype T] (A : T → U → U)
    (zero : ∀ x, A 0 x = x) (act : ∀ i j x, A i (A j x) = A (i+j) x)
    (D : Finset U) (closed : ∀ x ∈ D, ∀ i, A i x ∈ D)
    (free : ∀ x ∈ D, Function.Injective (fun i => A i x)) :
    Fintype.card T ∣ D.card := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨x,hx⟩ := h
      let E := univ.image (fun i => A i x)
      have sub : E ⊆ D := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact closed x hx i
      have lt : D \ E ⊂ D := by
        apply (ssubset_iff_of_subset sdiff_subset).mpr
        refine ⟨x,hx,fun hx' => (mem_sdiff.mp hx').2 ?_⟩
        exact mem_image.mpr ⟨0,mem_univ _,zero x⟩
      have z := ih _ lt (by
        intro y hy i
        obtain ⟨ys,ye⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨closed y ys i,fun bad => ye ?_⟩
        obtain ⟨j,_,e⟩ := mem_image.mp bad
        apply mem_image.mpr
        refine ⟨-i+j,mem_univ _,?_⟩
        rw [← act,e,act,neg_add_cancel,zero]) (fun y hy => free y (mem_sdiff.mp hy).1)
      have ce : E.card = Fintype.card T :=
        (card_image_of_injective _ (free x hx)).trans card_univ
      rw [← card_sdiff_add_card_eq_card sub]
      exact dvd_add z (by rw [ce])
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact dvd_zero _

theorem pow_dvd (n : ℕ) (h : 37 ∣ 2^n-1) : 36 ∣ n := by
  have a : 1 ≤ (2:ℕ)^n := Nat.two_pow_pos _
  have b := congrArg (fun m : ℕ => (m : ZMod 37)) (Nat.sub_add_cancel a)
  have c : ((↑(2^n-1:ℕ)) : ZMod 37) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simp only [Nat.cast_add,Nat.cast_one,c,zero_add,Nat.cast_pow,Nat.cast_ofNat] at b
  have u : ∀ i : Fin 36, (2 : ZMod 37)^i.val = 1 → i.val=0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  apply u ⟨n%36,Nat.mod_lt n (by decide)⟩
  have q : (2 : ZMod 37)^n = 2^(n%36) := by
    calc
      _ = (2 : ZMod 37)^(n%36+36*(n/36)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 37)^36=1 by decide,one_pow,mul_one]
  exact q.symm.trans b.symm

end Counting

end
end Legendre.Binary
