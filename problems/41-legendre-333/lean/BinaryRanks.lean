import BinarySpread

/-! Dimension possibilities and a uniform lower bound on full-rank
relative shifts. All stages are independent of symmetry on the signs. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

def active (S : AddSubgroup R) : Prop := ∃ x ∈ S, x ≠ (0:R)

theorem Data.large {p q : R} (h : Data p q) {s : C} (S : AddSubgroup R)
    (closed : Stable S) (sub : S ≤ kernel (dis p q s)) (used : active S) :
    2^36 ≤ Nat.card S := by
  obtain ⟨k,_,eq,l,hl⟩ := h.count S closed sub
  have nz : k≠0 := by
    intro z
    rw [z,pow_zero] at eq
    obtain ⟨x,hx,b⟩ := used
    exact b ((size_one S).mp eq x hx)
  rw [eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem card_top : Nat.card (⊤ : AddSubgroup R) = 2^333 := by
  let f : R ≃ (⊤ : AddSubgroup R) :=
    { toFun := fun r => ⟨r,by trivial⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr f,cardR]

theorem Data.prim_bound {p q : R} (h : Data p q) (P : Finset C)
    (ok : ∀ s ∈ P, active (primitivePart (dis p q s))) : P.card ≤ 6 := by
  let S (i : P) := primitivePart (dis p q i.val)
  have w := packing S (per 111) ⊤ le_top (fun _ => le_top)
    (by
      intro i x hx y hy
      have hh : x*y ∈ per 111 := by rw [mul_comm]; exact mult_ann hy _
      exact (proj_fixed hh).symm.trans ((inA _ _).mp (mult_ann hx.2 _)))
    (by
      intro i j hij x hx y hy
      exact h.prim_zero (s:=i.val) (t:=j.val) (fun a => hij (Subtype.ext a))
        (stable_prim _ x hx y) (by rw [mul_comm]; exact stable_prim _ y hy x))
    (fun i => h.large (s:=i.val) _ (stable_prim _) inf_le_left (ok _ i.property))
  have g : Nat.card (per 111)=2^111 := period_size 111 (by decide)
  rw [g,card_top,Fintype.card_coe,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))] at w
  omega

theorem Data.short_bound {p q : R} (h : Data p q) (P : Finset (ZMod 111))
    (ok : ∀ i ∈ P, ∃ s : C, p111 s=i ∧ active (shortPart (dis p q s))) : P.card ≤ 2 := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice (fun i : P => ok i.val i.property)
  let S (i : P) := shortPart (dis p q (r i))
  have bp : per 37 ≤ per 111 := by
    intro x hx
    have v := per_mul (r:=37) hx 3
    rwa [show (3:C)*37=111 by decide] at v
  have w := packing S (per 37) (per 111) bp (fun _ => inf_le_right)
    (by
      intro i x hx y hy
      exact h.per37 (s:=r i) (mult_k hx.1 y) (by rw [mul_comm]; exact mult_ann hy _))
    (by
      intro i j hij x hx y hy
      have t : p111 (r i) ≠ p111 (r j) := by
        rw [(hr i).1,(hr j).1]
        exact fun a => hij (Subtype.ext a)
      exact h.short_zero t (stable_short _ x hx y)
        (by rw [mul_comm]; exact stable_short _ y hy x))
    (fun i => h.large (s:=r i) _ (stable_short _) inf_le_left (hr i).2)
  have a : Nat.card (per 37) = 2^37 := period_size 37 (by decide)
  have b : Nat.card (per 111) = 2^111 := period_size 111 (by decide)
  rw [a,b,Fintype.card_coe,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))] at w
  omega

theorem Data.many {p q : R} (h : Data p q) :
    ∃ good : Finset C, 321 ≤ good.card ∧
      ∀ s ∈ good, Nat.card (space (dis p q s)) = 2^332 := by
  classical
  let P := univ.filter (fun s : C => active (primitivePart (dis p q s)))
  let U := univ.filter (fun i : ZMod 111 =>
    ∃ s : C, p111 s=i ∧ active (shortPart (dis p q s)))
  let L := fun i : ZMod 111 => univ.filter (fun s : C => p111 s=i)
  have hp := h.prim_bound P (fun _ z => (mem_filter.mp z).2)
  have hu := h.short_bound U (fun _ z => (mem_filter.mp z).2)
  have hl : ∀ i, (L i).card = 3 := fibers p111 onto111 3 (by simp [ZMod.card])
  have hw : (U.biUnion L).card ≤ 6 := by
    refine le_trans card_biUnion_le ?_
    simp only [hl,sum_const,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right 3 hu
  let bad := P ∪ U.biUnion L
  have hb : bad.card ≤ 12 := (card_union_le _ _).trans (by omega)
  refine ⟨univ \ bad,?_,?_⟩
  · have c := card_sdiff_add_card_eq_card (subset_univ bad)
    rw [card_univ,ZMod.card] at c
    omega
  · intro s hs
    have z : Nat.card (kernel (dis p q s)) = 1 := by
      apply (size_one _).mpr
      intro x hx
      apply Classical.byContradiction
      intro hx'
      apply (mem_sdiff.mp hs).2
      rcases ker_union hx hx' with a|a
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,a⟩))
      · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
          ⟨p111 s,mem_filter.mpr ⟨mem_univ _,s,rfl,a⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
    have eq := rank_relation (h.disG s)
    have t : (2:ℕ)^333=2^332*2 := pow_succ 2 332
    rw [z,mul_one,t] at eq
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0<(2:ℕ)) eq

theorem Data.reversed {p q : R} (h : Data p q) : Data p (rev q) := by
  refine ⟨h.1,?_,?_⟩
  · have g : rev G = G := by ext i; rw [rev_apply,G_apply,G_apply]
    have t := congrArg rev h.2.1
    rwa [rev_mul,g,rev_zero] at t
  · rw [rev_rev,mul_comm q (rev q),h.2.2]

def aligned (a b : C → ℤ) (r : Bool) (s : C) : R :=
  word (mask a (fun i => b (if r then s-i else i-s)))

theorem aligned_eq (a b : C → ℤ) (r : Bool) (s : C) :
    aligned a b r s = dis (signs a) (if r then rev (signs b) else signs b) s := by
  ext i
  rw [aligned,word_apply,mask,dis]
  change _ = signs a i + (e s * _) i
  rw [e_apply]
  cases r <;> simp [bit,signs,neg_sub,Legendre.neg]

/-- Kernel-checked binary rank restrictions in both orientations. -/
theorem rank_bounds {a b : C → ℤ} (h : IsPair a b) (r : Bool) :
    (∀ s, ∃ k : ℕ, Nat.card (space (aligned a b r s)) = 2^k ∧
       k ∈ [188,224,260,296,332]) ∧
    (∃ good : Finset C, 321 ≤ good.card ∧
       ∀ s ∈ good, Nat.card (space (aligned a b r s)) = 2^332) := by
  have c : Data (signs a) (if r then rev (signs b) else signs b) := by
    cases r
    · exact data_of_pair h
    · exact (data_of_pair h).reversed
  simp only [aligned_eq]
  exact ⟨c.possible,c.many⟩

end
end Legendre.Binary
