import Direct.BandFactors

/-! Ternary not-all-equal preserves a fixed proportion of the attainable degree after deletions, over any field. -/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Band
set_option maxHeartbeats 1900000

variable {I K : Type} [Field K] [DecidableEq I] {f g h : Map I K}
  {U V W S T Z : Finset I} {t m : ℕ}

/-- Degree witnesses are allowed to be empty to describe deleted words. -/
structure Live (f : Map I K) (U S : Finset I) : Prop where
  loc : OnSet f U
  off : f ∅ = 0
  sub : S ⊆ U
  good : S.Nonempty → cf f S ≠ 0

def nae (f g h : Map I K) (Y : Finset I) :=
  f Y + g Y + h Y - f Y*g Y - f Y*h Y - g Y*h Y

theorem nae_map (x : OnSet f U) (y : OnSet g V) (z : OnSet h W) :
    OnSet (nae f g h) (U ∪ V ∪ W) := by
  intro X Y a
  have l := x X Y (fun i b => a i (mem_union_left _ (mem_union_left V b)))
  have r := y X Y (fun i b => a i (mem_union_left _ (mem_union_right U b)))
  have s := z X Y (fun i b => a i (mem_union_right _ b))
  simp only [nae,l,r,s]

theorem Live.omit (x : Live f U S) (e : Disjoint U V) {X : Finset I} (a : X ⊆ V) :
    f X = 0 := by
  simpa [x.off] using (x.loc.strip e ∅ a).trans x.off

theorem Live.pair (x : Live f U S) (y : Live g V T) (z : Live h W Z)
    (d : Disjoint U V) (e : Disjoint U W) (o : Disjoint V W)
    (m : (S ∪ T).Nonempty) : cf (nae f g h) (S ∪ T) ≠ 0 := by
  have small := union_subset_union x.sub y.sub
  have a : Disjoint W (U ∪ V) := disjoint_union_right.mpr ⟨e.symm,o.symm⟩
  have eq : cf (nae f g h) (S ∪ T) =
      cf (fun Y => f Y + g Y - f Y * g Y) (S ∪ T) := by
    apply cf_eq
    intro Y hY
    simp [nae,z.omit a (hY.trans small)]
  rw [eq,cf_sub,cf_add,pair_product x.loc y.loc x.sub y.sub d]
  obtain hx | ⟨u,hu⟩ := S.eq_empty_or_nonempty
  · subst S
    rw [empty_union] at m ⊢
    obtain ⟨v,hv⟩ := m
    have b := x.loc.missing (disjoint_right.mp d (y.sub hv)) hv
    rw [b,show cf f ∅ = 0 by simp [cf,x.off],zero_add,zero_mul,sub_zero]
    exact y.good ⟨v,hv⟩
  have b := y.loc.missing (disjoint_left.mp d (x.sub hu)) (mem_union_left T hu)
  obtain hy | ⟨v,hv⟩ := T.eq_empty_or_nonempty
  · subst T
    rw [b,union_empty,show cf g ∅ = 0 by simp [cf,y.off],add_zero,mul_zero,sub_zero]
    exact x.good ⟨u,hu⟩
  have l := x.loc.missing (disjoint_right.mp d (y.sub hv)) (mem_union_right S hv)
  rw [b,l,zero_add,zero_sub,neg_ne_zero]
  exact mul_ne_zero (x.good ⟨u,hu⟩) (y.good ⟨v,hv⟩)

theorem Live.two (x : Live f U S) (y : Live g V T) (z : Live h W Z)
    (d : Disjoint U V) (e : Disjoint U W) (o : Disjoint V W) :
    ∃ Y, Live (nae f g h) (U ∪ V ∪ W) Y ∧
      2*(S.card+T.card+Z.card) ≤ 3*Y.card := by
  have l := nae_map x.loc y.loc z.loc
  have r : nae f g h ∅ = 0 := by simp [nae,x.off,y.off,z.off]
  by_cases a : T.card + S.card ≥ 2*Z.card
  · refine ⟨S ∪ T,⟨l,r,(union_subset_union x.sub y.sub).trans (subset_union_left),
      x.pair y z d e o⟩,?_⟩
    rw [card_union_of_disjoint (d.mono x.sub y.sub)]
    omega
  by_cases b : S.card + Z.card ≥ 2*T.card
  · refine ⟨S ∪ Z,⟨l,r,union_subset (x.sub.trans
      (subset_union_left.trans subset_union_left)) (z.sub.trans subset_union_right),?_⟩,?_⟩
    · rw [show nae f g h = nae f h g by funext Q; unfold nae;ring]
      exact x.pair z y e d o.symm
    rw [card_union_of_disjoint (e.mono x.sub z.sub)]
    omega
  refine ⟨T ∪ Z,⟨l,r,union_subset (y.sub.trans
    (subset_union_right.trans subset_union_left)) (z.sub.trans subset_union_right),?_⟩,?_⟩
  · rw [show nae f g h = nae g h f by funext Q; unfold nae;ring]
    exact y.pair z x o d.symm e.symm
  rw [card_union_of_disjoint (o.mono y.sub z.sub)]
  omega

/-- A complete ternary composition. At a leaf the weight is the
size of a chosen monomial or zero. -/
inductive Block (I K : Type) [DecidableEq I] [Field K] :
    ℕ → Map I K → Finset I → ℕ → Prop
  | word {U S : Finset I} {a : Map I K} (x : Live a U S) : Block I K 0 a U S.card
  | join {t i j k : ℕ} {a b c : Map I K} {U V W : Finset I}
      (x : Block I K t a U i) (y : Block I K t b V j) (z : Block I K t c W k)
      (d : Disjoint U V) (e : Disjoint U W) (o : Disjoint V W) :
      Block I K (t+1) (nae a b c) (U ∪ V ∪ W) (i+j+k)

theorem Block.retains (a : Block I K t f U m) :
    ∃ S, Live f U S ∧ 2^t*m ≤ 3^t*S.card := by
  induction a with
  | word x => exact ⟨_,x,by simp⟩
  | @join t i j k a b c U V W _ _ _ d e o A B C =>
    obtain ⟨S,x,hx⟩ := A
    obtain ⟨T,y,hy⟩ := B
    obtain ⟨Z,z,hz⟩ := C
    obtain ⟨Y,l,p⟩ := x.two y z d e o
    refine ⟨Y,l,?_⟩
    rw [pow_succ,pow_succ]
    have u := Nat.mul_le_mul_left (3^t) p
    linarith only [hx,hy,hz,u]

theorem Block.large (a : Block I K t f U m) {k : ℕ}
    (size : 3^t*k < 2^t*m) : ¬ Below (k+1) f := by
  obtain ⟨S,l,b⟩ := a.retains
  have g : k < S.card := lt_of_not_ge fun p =>
    not_lt.mpr ((b.trans (Nat.mul_le_mul_left _ p))) size
  exact fun low => l.good (card_pos.mp (by omega)) (low _ g)

end Direct.Band
