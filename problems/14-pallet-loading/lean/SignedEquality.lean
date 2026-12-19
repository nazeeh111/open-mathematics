import SignedPeriod

/-! Strict equality at the long-side bar bound.
Either the high product or the low product can be the strict minimum. -/
namespace PalletLoading.Signed
open Finset Lines Grids

variable {a b W H L M K Q S n m : ℕ} {Z : Fin n → Box}

/-- Record the multiplicities of the two ordinary samples. -/
def Strict (b W H Q S K : ℕ) : Prop :=
  (Q=W/b ∧ S=H/b ∧ K=W%b*(H%b) ∧ K<(b-W%b)*(b-H%b)) ∨
  (Q=W/b+1 ∧ S=H/b+1 ∧ K=(b-W%b)*(b-H%b) ∧ K<W%b*(H%b))

theorem full_of_strict (ok : Good Z W H a b) (hb : 0<b)
    (p : (missing Z W H).card=K) (h : Strict b W H Q S K) :
    Full Z W H b Q S := by
  have aux : (shadow b (missing Z W H)).card ≤ K := le_trans card_image_le p.le
  have inside (z : ℕ × ℕ) (hz : z ∈ missing Z W H) :
      (z.1%b,z.2%b) ∈ shadow b (missing Z W H) := mem_image.mpr ⟨z,hz,rfl⟩
  have hw := Nat.mod_lt W hb
  have hh := Nat.mod_lt H hb
  rcases h with ⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩
  · have he : upperBlock W H b = shadow b (missing Z W H) := by
      rcases ok.blocks (Or.inr rfl) hb with sub|sub
      · apply eq_of_subset_of_card_le sub
        rw [upperBlock,card_product,axis_card,axis_card]
        exact aux
      · have p' := (card_le_card sub).trans aux
        rw [lowerBlock,card_product,axis_card,axis_card] at p'
        omega
    refine ⟨⟨W%b,hw,?_,?_⟩,⟨H%b,hh,?_,?_⟩⟩
    · have e := residue_count hw W
      simp only [lt_self_iff_false,if_false] at e
      omega
    · intro z hz
      have e := inside z hz
      rw [← he,upperBlock,mem_product,axis_mem,axis_mem] at e
      omega
    · have e := residue_count hh H
      simp only [lt_self_iff_false,if_false] at e
      omega
    · intro z hz
      have e := inside z hz
      rw [← he,upperBlock,mem_product,axis_mem,axis_mem] at e
      omega
  · have he : lowerBlock W H b = shadow b (missing Z W H) := by
      rcases ok.blocks (Or.inr rfl) hb with sub|sub
      · have p' := (card_le_card sub).trans aux
        rw [upperBlock,card_product,axis_card,axis_card] at p'
        omega
      · apply eq_of_subset_of_card_le sub
        rw [lowerBlock,card_product,axis_card,axis_card]
        exact aux
    have wp : 0<W%b := by
      by_contra! l
      rw [show W%b=0 by omega,zero_mul] at k
      omega
    have hp : 0<H%b := by
      by_contra! l
      rw [show H%b=0 by omega,mul_zero] at k
      omega
    refine ⟨⟨0,hb,?_,?_⟩,⟨0,hb,?_,?_⟩⟩
    · have e := residue_count hb W
      rw [if_pos wp] at e
      omega
    · intro z hz
      have e := inside z hz
      rw [← he,lowerBlock,mem_product,axis_mem,axis_mem] at e
      omega
    · have e := residue_count hb H
      rw [if_pos hp] at e
      omega
    · intro z hz
      have e := inside z hz
      rw [← he,lowerBlock,mem_product,axis_mem,axis_mem] at e
      omega

theorem shrink (ha : 0<a) (hb : a<b) (s : Strict b W H Q S K)
    (area : W*H=n*(a*b)+K) (width : L+a*Q=W) (height : M+a*S=H)
    (small : L*M=m*(a*(b-a))+K) (p : RealPacks W H a b n) :
    RealPacks L M a (b-a) m := by
  obtain ⟨Z,ok⟩ := integer_boxes p
  have cost := ok.waste area
  have full := full_of_strict ok (by omega) cost s
  refine transfer ok full cost (d:=-(a:ℤ)) (fun _ hi => safe_down hb.le hi)
    ?_ ?_ small ha (by omega)
  · rw [neg_mul,← Nat.cast_mul]
    omega
  · rw [neg_mul,← Nat.cast_mul]
    omega

theorem grow (ha : 0<a) (hb : 0<b) (s : Strict b W H Q S K)
    (area : W*H=n*(a*b)+K) (width : W+a*Q=L) (height : H+a*S=M)
    (big : L*M=m*(a*(b+a))+K) (p : RealPacks W H a b n) :
    RealPacks L M a (b+a) m := by
  obtain ⟨Z,ok⟩ := integer_boxes p
  have cost := ok.waste area
  have full := full_of_strict ok hb cost s
  refine transfer ok full cost (d:=(a:ℤ)) (fun _ hi => safe_up _ hi)
    ?_ ?_ big ha (by omega)
  · rw [← Nat.cast_mul]
    omega
  · rw [← Nat.cast_mul]
    omega

/-- The source and target may use different orderings of their two sides. -/
theorem one_step (ha : 0<a) (hb : 0<b)
    (u : Strict b W H Q S K) (v : Strict (b+a) (W+a*Q) (H+a*S) Q S K)
    (low : W*H=n*(a*b)+K) (high : (W+a*Q)*(H+a*S)=m*(a*(b+a))+K) :
    RealPacks W H a b n ↔ RealPacks (W+a*Q) (H+a*S) a (b+a) m := by
  constructor
  · exact grow ha hb u low rfl rfl high
  · intro p
    have z := shrink (L:=W) (M:=H) (m:=n) ha (by omega : a<b+a) v high rfl rfl
      (by rw [Nat.add_sub_cancel];exact low) p
    rwa [Nat.add_sub_cancel] at z

#print axioms full_of_strict
#print axioms shrink
#print axioms grow
#print axioms one_step
end PalletLoading.Signed
