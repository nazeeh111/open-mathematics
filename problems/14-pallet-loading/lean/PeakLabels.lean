import PeakGeometry

/-! Artificial labels. A block is specified by the set of clean
nonpeaks strictly to its left. Two peaks with identical such sets
are in the same block. -/
namespace PalletLoading.Central.Columns
open Finset Lines Samples

variable {n Q d b x y z i p u v m : ℕ} {Z : Fin n → Box} {D : ℕ → ℕ}

def before (F : Finset ℕ) (x : ℕ) := F.filter (fun t => t<x)

theorem before_between {F : Finset ℕ} (same : before F x=before F y)
    (left : x≤z) (right : z<y) : z∉F := by
  intro f
  have e : z∈before F y := mem_filter.mpr ⟨f,right⟩
  rw [← same] at e
  exact (Nat.not_lt_of_le left) (mem_filter.mp e).2

theorem before_const {F : Finset ℕ} (same : before F x=before F y)
    (left : x≤z) (right : z≤y) : before F x=before F z := by
  ext i
  constructor
  · intro hi
    have := mem_filter.mp hi
    exact mem_filter.mpr ⟨this.1,by omega⟩
  · intro hi
    rw [same]
    have := mem_filter.mp hi
    exact mem_filter.mpr ⟨this.1,by omega⟩

theorem le_pref (b x : ℕ) (f : ℕ→ℕ) : f x≤pref b x f := by
  have hx : x ∈ cols (x+1) b (x%b) := by simp [cols,res,axis_mem]
  exact single_le_sum (fun _ _ => Nat.zero_le _) hx

theorem le_sample (d : ℕ) (inside : x<wall d Q) (f : ℕ→ℕ) :
    pref (side d) x f≤sample d Q f (x%side d) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro t ht
  simp only [cols,res,mem_filter,axis_mem] at ht ⊢
  omega

theorem pref_gap (xy : x<y) (same : x%b=y%b) (f : ℕ→ℕ) :
    pref b x f + f y ≤ pref b y f := by
  have fresh : y∉cols (x+1) b (x%b) := by simp [cols,res,axis_mem]; omega
  have sub : insert y (cols (x+1) b (x%b)) ⊆ cols (y+1) b (y%b) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|old
    · simp [cols,res,axis_mem]
    simp only [cols,res,mem_filter,axis_mem] at old ⊢
    omega
  have e := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert fresh,add_comm] at e
  exact e

theorem across_period (xy : x<y) (same : x%side d=y%side d) :
    upperLabel Z d x≤upperLabel Z d y ∧ lowerLabel Z d x≤lowerLabel Z d y := by
  have a := pref_gap xy same (A d Z)
  have j := pref_gap xy same (J d Z)
  unfold upperLabel lowerLabel
  omega

theorem Clean.block_mono (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (hx : x∈highs d Q Z D) (hy : y∈highs d Q Z D) (xy : x≤y)
    (same : before (flats d Q Z D) x=before (flats d Q Z D) y) :
    upperLabel Z d x≤upperLabel Z d y ∧ lowerLabel Z d x≤lowerLabel Z d y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases xy.eq_or_lt with rfl|lt
    · exact ⟨le_rfl,le_rfl⟩
    obtain ⟨_,cx,px⟩ := high_iff.mp hx
    obtain ⟨wy,cy,py⟩ := high_iff.mp hy
    by_cases near : y<x+side d
    · exact s.monotone h g wy lt near cx cy px py
    have hb : 0<side d := by unfold side; omega
    let z := y-side d
    have add : z+side d=y := Nat.sub_add_cancel (by omega)
    have rem : z%side d=y%side d := by
      rw [← add,Nat.add_mod_right]
    have hz : z∈highs d Q Z D := by
      by_contra bad
      apply before_between same (show x≤z by omega) (show z<y by omega)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),rem.symm ▸ cy⟩,bad⟩
    have left := ih z (by omega) hz (by omega) (before_const same (by omega) (by omega))
    have right := across_period (Z:=Z) (by omega : z<y) rem
    omega

def labelSet (Z : Fin n → Box) (d x : ℕ) := Ioc (lowerLabel Z d x) (upperLabel Z d x)

theorem label_count : (labelSet Z d x).card=A d Z x := by
  have e := le_pref (side d) x (A d Z)
  rw [labelSet,Nat.card_Ioc,lowerLabel,upperLabel]
  omega

theorem Clean.label_convex (s : Clean d Q Z u v m D)
    (h : Case d Q) (g : Good Z (wall d Q) (roof d) 19 (side d))
    (hx : x∈highs d Q Z D) (hy : y∈highs d Q Z D) (hz : z∈highs d Q Z D)
    (xy : x≤y) (yz : y≤z)
    (same : before (flats d Q Z D) x=before (flats d Q Z D) z)
    (left : p∈labelSet Z d x) (right : p∈labelSet Z d z) :
    p∈labelSet Z d y := by
  have f := before_const same xy yz
  have l := s.block_mono h g hx hy xy f
  have r := s.block_mono h g hy hz yz (f.symm.trans same)
  exact mem_Ioc.mpr ⟨r.2.trans_lt (mem_Ioc.mp right).1,(mem_Ioc.mp left).2.trans l.1⟩

def marked (u v : ℕ) :=
  ((range v) ×ˢ (range u)).image (fun k => 4*(k.1+1)+k.2+1)

theorem marked_card : (marked u v).card≤u*v := by
  unfold marked
  refine card_image_le.trans ?_
  rw [card_product,card_range,card_range,Nat.mul_comm]

theorem mark_ord {i r : ℕ} (pos : 1≤i) (lim : i≤v) (low : 1≤r)
    (high : r≤u) : 4*i+r ∈ marked u v := by
  exact mem_image.mpr ⟨(i-1,r-1),mem_product.mpr
    ⟨mem_range.mpr (by simp;omega),mem_range.mpr (by simp;omega)⟩,by simp;omega⟩

def ordinal (Z : Fin n → Box) (d x p : ℕ) := p-4*pref (side d) x (J d Z)

theorem ordinal_bounds (label : p∈labelSet Z d x) :
    pref (side d) x (A d Z)-A d Z x < ordinal Z d x p ∧
    ordinal Z d x p≤pref (side d) x (A d Z) ∧
    p=4*pref (side d) x (J d Z)+ordinal Z d x p := by
  simp only [labelSet,mem_Ioc,lowerLabel,upperLabel] at label
  unfold ordinal
  omega

theorem Clean.label_bound (s : Clean d Q Z u v m D)
    (hx : x∈highs d Q Z D) (label : p∈labelSet Z d x) :
    p≤4*v+u ∧ (p∉marked u v →
      side d-30≤x%side d ∧ u<ordinal Z d x p ∧ ordinal Z d x p≤4) := by
  obtain ⟨ix,cx,jx⟩ := high_iff.mp hx
  have pos := le_pref (side d) x (J d Z)
  have a : pref (side d) x (A d Z)≤Asum d Q Z (x%side d) := le_sample d ix _
  have j : pref (side d) x (J d Z)≤Jsum d Q Z (x%side d) := le_sample d ix _
  obtain ⟨low,high,eq⟩ := ordinal_bounds label
  have rem := Nat.mod_lt x (by unfold side; omega : 0<side d)
  by_cases ordinaryX : x%side d<side d-30
  · obtain ⟨asum,jsum⟩ := s.ordinary_eq _ rem cx (if_pos ordinaryX)
    refine ⟨by omega,fun no => ?_⟩
    exact False.elim (no (eq.symm ▸ mark_ord (i:=pref (side d) x (J d Z))
      (r:=ordinal Z d x p) (u:=u) (v:=v) (by omega) (by omega) (by omega) (by omega)))
  obtain ⟨asum,jsum⟩ := s.special_eq _ rem cx (if_neg ordinaryX)
  refine ⟨by omega,fun no => ⟨by omega,?_,?_⟩⟩
  · by_contra! bad
    apply no
    rw [eq]
    exact mark_ord (by omega) (by omega) (by omega) bad
  · by_contra! bad
    apply no
    rw [show p = 4*(pref (side d) x (J d Z)+1)+(ordinal Z d x p-4) by omega]
    exact mark_ord (by omega) (by omega) (by omega) (by omega)

#print axioms pref_gap
#print axioms Clean.block_mono
#print axioms Clean.label_convex
#print axioms Clean.label_bound
end PalletLoading.Central.Columns
