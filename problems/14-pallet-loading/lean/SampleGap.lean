import SampleExtend
import SupportSample
import SamplePeaks

/-! On a board 37 by 30, exactly one split of 46 tiles of size 3 by 8
passes the full sampling test. That split would force a column made
entirely of horizontal tiles, which contradicts a sample of three rows.
Three grids attain 45. -/

namespace PalletLoading.Support.Sampling.Gap
open AxisChange Lines Grids Finset

variable {k l : ℕ} {Z : Fin 46 → Box}

/-- Over all real scales the split (18,28) passes with 3 as unit. -/
theorem three : RealTable 37 30 3 8 18 28 := by
  apply (first_iff (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨⟨45,55,?_,?_,?_⟩,⟨75,87,?_,?_,?_⟩⟩
  · intro w q t _ _ _ f
    have a := f 10 0 (by decide)
    have b := f 2 3 (by decide)
    norm_num at a b ⊢
    linarith
  · intro w q t _ _ _ f
    have a := f 10 0 (by decide)
    have b := f 2 3 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z t _ ht _ f
    have a := f 7 2 (by decide)
    norm_num at a ⊢
    linarith
  · intro z q t _ _ _ f
    have a := f 12 0 (by decide)
    have b := f 7 2 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z q t _ _ _ f
    have a := f 12 0 (by decide)
    have b := f 7 2 (by decide)
    norm_num at a b ⊢
    linarith
  · intro w t _ ht _ f
    have b := f 2 3 (by decide)
    norm_num at b ⊢
    linarith

/-- The other unit admits the same split. The two adjacent heights
on each side are (8,12) and (3,8). -/
theorem eight : RealTable 37 30 8 3 28 18 := by
  apply (first_iff (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨⟨8,12,?_,?_,?_⟩,⟨3,8,?_,?_,?_⟩⟩
  · intro w q t _ _ _ f
    have a := f 0 10 (by decide)
    have b := f 3 2 (by decide)
    norm_num at a b ⊢
    linarith
  · intro w q t _ _ _ f
    have a := f 0 10 (by decide)
    have b := f 3 2 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z t _ _ _ f
    have a := f 2 7 (by decide)
    norm_num at a ⊢
    linarith
  · intro z q t _ _ _ f
    have a := f 0 12 (by decide)
    have b := f 2 7 (by decide)
    norm_num at a b ⊢
    linarith
  · intro z q t _ _ _ f
    have a := f 0 12 (by decide)
    have b := f 2 7 (by decide)
    norm_num at a b ⊢
    linarith
  · intro w t _ _ _ f
    have a := f 0 10 (by decide)
    have b := f 3 2 (by decide)
    norm_num at a b ⊢
    linarith

/-- Two column ratios and one row ratio suffice to force the split. -/
theorem only (t : k+l=46) (f : Table 37 30 8 3 l k) : k=18 ∧ l=28 := by
  obtain ⟨C,D,b,x,y⟩ := f
  have s := x 3 1 (by decide)
  have u := x 5 2 (by decide)
  have v := y 8 3 (by decide)
  rw [show wall 37 8 3 3 1=13 by decide] at s
  rw [show wall 37 8 3 5 2=24 by decide] at u
  rw [show wall 30 8 3 8 3=30 by decide] at v
  change l*1 ≤ 2*C 4+1*C 5 at s
  change l*2 ≤ 1*C 4+4*C 5 at u
  change k*3 ≤ 2*D 3+6*D 4 at v
  have a := b 4 3 (by decide) (by decide)
  have d := b 4 4 (by decide) (by decide)
  have e := b 5 3 (by decide) (by decide)
  have h := b 5 4 (by decide) (by decide)
  have i : 8*C 4+3*k≤120 := by omega
  have j : 8*C 5+3*k≤150 := by omega
  rcases (show k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 by omega)
    with h|h|h|h|h|h|h <;> omega

/-- At least 31 columns are full. Positive vertical counts in those
columns would already require 93 incidences, while only 84 exist. -/
private theorem plentiful (S : Finset (ℕ×ℕ)) (v : ℕ → ℕ) (size : S.card=6)
    (mass : ∑ x ∈ axis 0 37, v x=84)
    (local_count : ∀ x ∈ axis 0 37, (∀ y ∈ axis 0 30, (x,y) ∉ S) →
      v x=0 ∨ 3≤v x) :
    ∃ x ∈ axis 0 37, v x=0 ∧ ∀ y ∈ axis 0 30, (x,y) ∉ S := by
  let T := axis 0 37 \ S.image Prod.fst
  have few : (S.image Prod.fst).card ≤ 6 := card_image_le.trans size.le
  have many : 31≤T.card := by
    have a := le_card_sdiff (S.image Prod.fst) (axis 0 37)
    rw [axis_card] at a
    exact le_trans (by omega) a
  by_contra bad
  have local_bound (x) (hx : x ∈ T) : 3≤v x := by
    obtain ⟨mem,avoid⟩ := mem_sdiff.mp hx
    have clear (y) (_ : y ∈ axis 0 30) : (x,y) ∉ S :=
      fun z => avoid (mem_image.mpr ⟨(x,y),z,rfl⟩)
    exact (local_count x mem clear).resolve_left (fun e => bad ⟨x,mem,e,clear⟩)
  have lower := sum_le_sum local_bound
  rw [sum_const,smul_eq_mul] at lower
  have upper : ∑ x ∈ T, v x ≤ ∑ x ∈ axis 0 37, v x :=
    sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_sdiff.mp hx).1) (fun _ _ _ => Nat.zero_le _)
  omega

private theorem covered_at {n W H x y : ℕ} {B : Fin n → Box}
    (hx : x ∈ axis 0 W) (hy : y ∈ axis 0 H) (clear : (x,y) ∉ missing B W H) :
    (x,y) ∈ cover B := by
  by_contra bad
  exact clear (mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,bad⟩)

private theorem pure (g : Good Z 37 30 3 8) (t : total Z 3=28) :
    ∃ x ∈ axis 0 37, Lines.count Z x 3=0 ∧
      ∀ y ∈ axis 0 30, (x,y) ∈ cover Z := by
  have mass : ∑ x ∈ axis 0 37, Lines.count Z x 3 = 84 := by
    rw [Peaks.total_hits g,t]
  have local_count (x) (hx : x ∈ axis 0 37)
      (clear : ∀ y ∈ axis 0 30, (x,y) ∉ missing Z 37 30) :
      Lines.count Z x 3=0 ∨ 3≤Lines.count Z x 3 := by
    have line := (g.full hx clear).symm.trans (g.by_width (by decide) x)
    omega
  obtain ⟨x,hx,zero,clear⟩ := plentiful (missing Z 37 30) (fun x => Lines.count Z x 3)
    (g.waste (K:=6) (by decide)) mass local_count
  exact ⟨x,hx,zero,fun y hy => covered_at hx hy (clear y hy)⟩

private theorem present {x m : ℕ} {i : Fin 46} (hx : x ∈ (Z i).xs) (w : (Z i).w=m) :
    1≤Lines.count Z x m := by
  unfold Lines.count
  have f := single_le_sum (f:=fun j => if x ∈ (Z j).xs ∧ (Z j).w=m then 1 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  simpa only [if_pos (And.intro hx w)] using f

private theorem obstruction (g : Good Z 37 30 3 8) (t : total Z 3=28) : False := by
  obtain ⟨x,_,zero,full⟩ := pure g t
  let B := Samples.flipped Z
  have gf : Good B 30 37 3 8 := g.flip
  have row (y) (hy : y ∈ axis 0 30) : Lines.count B y 8≤9 := by
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp (full y hy)
    obtain ⟨xi,yi⟩ := mem_product.mp hit
    have h : (Z i).h=3 := by
      rcases g.dir i with ⟨w,_⟩|⟨_,w⟩
      · have g : 1≤Lines.count Z x 3 := present (x:=x) xi w
        exact False.elim (Nat.not_succ_le_zero 0 (g.trans_eq zero))
      · exact w
    have active : 1≤Lines.count B y 3 := present (Z:=B) (i:=i) yi h
    have := Samples.line gf (by decide) y
    omega
  have sz : (res 8 6 (axis 0 30)).card=3 := by
    have e := residue_count (by decide : 6<8) 30
    rw [if_neg (by decide : ¬6<30%8)] at e
    omega
  have small : total B 8 ≤ 27 := by
    rw [← gf.count_total (by decide : 6<8)]
    calc
      _ ≤ ∑ _ ∈ res 8 6 (axis 0 30), (9:ℕ) :=
        sum_le_sum fun y hy => row y (mem_filter.mp hy).1
      _ = 27 := by rw [sum_const,smul_eq_mul,sz]
  have split : total Z 8+total B 8=46 := Samples.orientation g (by decide)
  have := g.tile_total (by decide)
  omega

theorem no_46 : ¬RealPacks 37 30 3 8 46 := by
  intro p
  obtain ⟨o,h⟩ := original.mp p
  let q := fun i => !(o i)
  have turn : Oriented 37 30 8 3 3 8 q := by
    obtain ⟨x,y,f,s⟩ := h
    have r (a b : ℕ) (i) : size a b (q i) = size b a (o i) := by
      unfold q
      cases o i <;> rfl
    refine ⟨x,y,?_,?_⟩
    · simp only [r]
      exact f
    · simp only [r]
      exact s
  have t := only ((add_comm _ _).trans (split q)) (table_of_oriented (by decide) (by decide) turn)
  obtain ⟨B,g,e,_⟩ := oriented_boxes turn (by decide)
  exact obstruction ⟨fun i => (g.dir i).symm,g.xL,g.yL,g.sep⟩ (e.trans t.2)

def grids : List Box := [⟨0,0,32,6⟩,⟨0,6,16,24⟩,⟨16,6,21,24⟩]

theorem exact_count (n : ℕ) : RealPacks 37 30 3 8 n ↔ n≤45 := by
  have cert : Cert 37 30 3 8 3 (45*(3*8)) := by
    apply Samples.list_cert grids
    · simp [grids,Aligned]
    · simp [grids,Within]
    · simp [grids,List.pairwise_cons,Apart]
  refine ⟨?_,Samples.restrict (cert.sound (by decide) (by decide))⟩
  intro p
  by_contra big
  exact no_46 (Samples.restrict p (by omega))

theorem passing (t : k+l=46) :
    RealTable 37 30 3 8 k l ∧ RealTable 37 30 8 3 l k ↔ k=18 ∧ l=28 := by
  constructor
  · intro h
    exact only t ((real_iff (by decide) (by decide)).mp h.2)
  · rintro ⟨rfl,rfl⟩
    exact ⟨three,eight⟩

#print axioms three
#print axioms eight
#print axioms only
#print axioms no_46
#print axioms exact_count
#print axioms passing
end PalletLoading.Support.Sampling.Gap
