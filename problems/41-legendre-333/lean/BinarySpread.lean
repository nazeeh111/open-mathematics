import BinaryDimension

/-! Direct sums of the two types of even kernels. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

theorem per_iff (x : R) (r : C) : x ∈ per r ↔ ∀ i, x (i-r)=x i := by
  rw [inP]
  constructor
  · intro h i
    rw [← e_apply,h]
  · intro h
    ext i
    rw [e_apply,h]

theorem period_size (n : ℕ) [NeZero n] (dn : n ∣ 333) :
    Nat.card (per (n:C)) = 2^n := by
  let f := ZMod.castHom dn (ZMod n)
  have zn : f (n:C) = 0 := by rw [map_natCast,ZMod.natCast_self]
  let a : (ZMod n → F) → per (n:C) := fun y =>
    ⟨word (fun i => y (f i)),(per_iff _ _).mpr (fun i => by
      simp only [word_apply,map_sub,zn,sub_zero])⟩
  let b : per (n:C) → (ZMod n → F) := fun x j => x.val (j.val:C)
  let v : (ZMod n → F) ≃ per (n:C) :=
    { toFun := a, invFun := b
      left_inv := by
        intro y
        funext j
        change word (fun i => y (f i)) (j.val:C) = y j
        rw [word_apply,map_natCast,ZMod.natCast_zmod_val]
      right_inv := by
        intro x
        apply Subtype.ext
        ext i
        change word (fun z => x.val ((f z).val:C)) i = x.val i
        rw [word_apply]
        have e : f i = (i.val : ZMod n) := by
          rw [← map_natCast f,ZMod.natCast_zmod_val]
        have u : i = ((i.val % n:ℕ):C) + ((i.val / n:ℕ):C)*(n:C) := by
          rw [mul_comm,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
        have t := (per_iff _ _).mp (per_mul x.property ((i.val/n:ℕ):C)) i
        rw [show i - ((i.val/n:ℕ):C)*(n:C) = ((i.val%n:ℕ):C) from
          sub_eq_iff_eq_add.mpr u] at t
        rw [e,ZMod.val_natCast]
        exact t }
  rw [← Nat.card_congr v,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [ZMod.card]

theorem proj_mem (x : R) : proj*x ∈ per 111 := by
  rw [inP,← mul_assoc,proj,mul_add,mul_add,e_add,e_add,mul_one,
      show (111:C)+111=222 by decide,show (111:C)+222=0 by decide,e_zero]
  rw [add_comm _ (1:R),← add_assoc]

theorem proj_fixed {x : R} (h : x ∈ per 111) : proj*x=x := by
  have a := (inP _ _).mp h
  have b := (inP _ _).mp (per_mul h 2)
  rw [show (2:C)*111=222 by decide] at b
  rw [proj,add_mul,add_mul,one_mul,a,b,twice,zero_add]

def primitivePart (d : R) := kernel d ⊓ ann proj
def shortPart (d : R) := kernel d ⊓ per 111

theorem stable_prim (d : R) : Stable (primitivePart d) :=
  fun _ h y => ⟨mult_k h.1 y,mult_ann h.2 y⟩
theorem stable_short (d : R) : Stable (shortPart d) :=
  fun _ h y => ⟨mult_k h.1 y,mult_ann h.2 y⟩

theorem ker_union {d x : R} (h : x ∈ kernel d) (a : x ≠ 0) :
    (∃ u ∈ primitivePart d, u ≠ (0:R)) ∨ (∃ v ∈ shortPart d, v ≠ (0:R)) := by
  by_cases hp : proj*x=0
  · exact Or.inl ⟨x, ⟨h,(inA _ _).mpr hp⟩,a⟩
  · exact Or.inr ⟨proj*x,⟨by rw [mul_comm]; exact mult_k h _,proj_mem x⟩,hp⟩

theorem Data.partner {p q x : R} {s : C} (h : Data p q)
    (a : x ∈ kernel (dis p q s)) (ne : x ≠ 0) : x*q ≠ 0 := by
  intro b
  have ⟨u,v⟩ := (inK _ _).mp a
  rw [dis,add_mul,mul_assoc,mul_comm q x,b,mul_zero,add_zero] at u
  have t := congrArg (· * x) h.2.2
  dsimp only at t
  rw [add_mul,mul_assoc,u,mul_zero,mul_assoc,mul_comm q x,b,mul_zero,
      zero_add,add_mul,one_mul,v,add_zero] at t
  exact ne t.symm

theorem shared {p q x : R} {s t : C}
    (a : x ∈ kernel (dis p q s)) (b : x ∈ kernel (dis p q t)) :
    x*q ∈ per (s-t) := by
  have h1 := ((inK _ _).mp a).1.trans ((inK _ _).mp b).1.symm
  rw [dis,dis,add_mul,add_mul,add_right_inj,mul_assoc,mul_assoc,mul_comm q x] at h1
  rw [inP,sub_eq_add_neg,add_comm,← e_add,mul_assoc,h1,← mul_assoc,
    e_add,neg_add_cancel,e_zero,one_mul]

theorem Data.prim_zero {p q x : R} {s t : C} (h : Data p q) (st : s ≠ t)
    (a : x ∈ primitivePart (dis p q s)) (b : x ∈ primitivePart (dis p q t)) :
    x=0 := by
  by_contra n
  have v := shared a.1 b.1
  have nz := h.partner a.1 n
  have k := mult_k a.1 q
  have pp := (inA _ _).mp (mult_ann a.2 q)
  have u : x*q ∈ per 111 := by
    rcases h.stab k v nz with r|r|r
    · exact absurd (sub_eq_zero.mp r) st
    · rwa [r] at v
    · rw [r] at v
      have z := per_mul v 2
      rwa [show (2:C)*222=111 by decide] at z
  exact nz ((proj_fixed u).symm.trans pp)

theorem Data.short_zero {p q x : R} {s t : C} (h : Data p q)
    (st : p111 s ≠ p111 t)
    (a : x ∈ shortPart (dis p q s)) (b : x ∈ shortPart (dis p q t)) :
    x=0 := by
  by_contra n
  have ne : p111 (s-t) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr st
  rcases h.stab (mult_k a.1 q) (shared a.1 b.1) (h.partner a.1 n) with r|r|r <;>
    rw [r] at ne <;> exact ne (by decide)

theorem packing {I : Type} [Fintype I]
    (S : I → AddSubgroup R) (B W : AddSubgroup R)
    (inW : B ≤ W) (sub : ∀ i, S i ≤ W)
    (zero : ∀ i, ∀ x ∈ S i, ∀ y ∈ B, x*y = (0:R))
    (disj : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x*y = (0:R))
    (big : ∀ i, 2^36 ≤ Nat.card (S i)) :
    Nat.card B * 2^(36 * Fintype.card I) ≤ Nat.card W := by
  classical
  let T := (i : I) → S i
  let f : B × T → W := fun z =>
    ⟨z.1.val+∑ i, (z.2 i).val,W.add_mem (inW z.1.property)
      (W.sum_mem fun i _ => sub i (z.2 i).property)⟩
  have inj : Function.Injective f := by
    rintro ⟨b,u⟩ ⟨c,v⟩ e0
    have a := congrArg Subtype.val e0
    change b.val+(∑ i, (u i).val)=c.val+∑ i, (v i).val at a
    have uv : u=v := by
      funext i
      let x := (u i).val-(v i).val
      have hx : x ∈ S i := (S i).sub_mem (u i).property (v i).property
      have cut (w : T) : x * ∑ j, (w j).val = x * (w i).val := by
        rw [mul_sum,sum_eq_single i]
        · intro j _ hj
          exact disj i j (Ne.symm hj) x hx _ (w j).property
        · simp
      have z := congrArg (x * ·) a
      dsimp only at z
      rw [mul_add,mul_add,zero i x hx _ b.property,zero i x hx _ c.property,
        zero_add,zero_add,cut,cut] at z
      have sq : x*x=0 := by
        change x * ((u i).val-(v i).val)=0
        rw [mul_sub,z,sub_self]
      exact Subtype.ext (sub_eq_zero.mp (sq_zero sq))
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel a)) rfl
  have q := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod] at q
  refine le_trans (Nat.mul_le_mul_left _ ?_) q
  change 2^(36*Fintype.card I) ≤ Nat.card ((i:I) → S i)
  rw [Nat.card_pi,pow_mul,← Finset.card_univ,← prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => big i)

end
end Legendre.Binary
