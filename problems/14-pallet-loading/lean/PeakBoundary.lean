import PeakLabels
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum

/-! A vertical tile crossing a block boundary must meet one of the
two neighboring clean nonpeaks. Each neighbor meets at most two
vertical tiles. -/
namespace PalletLoading.Central.Columns
open Finset Lines

variable {n x y z : ℕ} {Z : Fin n → Box} {F P L R : Finset ℕ} {i : Fin n}

def together (F P : Finset ℕ) :=
  ∀ x∈P, ∀ y∈P, before F x=before F y

def tiles (Z : Fin n → Box) (S : Finset ℕ) :=
  S.biUnion (fun x => univ.filter (fun i => touch Z i x))

theorem tiles_mem : i∈tiles Z P ↔ ∃ x∈P, touch Z i x := by
  simp [tiles]

theorem tiles_adjacent (same : together F P) (xP : x∈P)
    (low : ∀ z∈F, count Z z 19 ≤ 2) :
    (tiles Z P ∩ tiles Z (before F x)).card≤2 ∧
    (tiles Z P ∩ tiles Z (F \ before F x)).card≤2 := by
  constructor
  · let L := before F x
    rcases L.eq_empty_or_nonempty with empty|ne
    · change (tiles Z P ∩ tiles Z L).card≤2
      simp [empty,tiles]
    let z := L.max' ne
    have zL : z∈before F x := L.max'_mem ne
    have zF := (mem_filter.mp zL).1
    have bound : hits Z univ z≤2 := (hits_all).trans_le (low z zF)
    refine (card_le_card ?_).trans bound
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    obtain ⟨y,yP,ey⟩ := tiles_mem.mp hi
    obtain ⟨w,wL,ew⟩ := tiles_mem.mp hj
    have beforeY : z∈before F y := (same x xP y yP) ▸ zL
    exact mem_filter.mpr ⟨mem_univ _,touch_between (L.le_max' w wL)
      (mem_filter.mp beforeY).2.le ew ey⟩
  · let R := F \ before F x
    rcases R.eq_empty_or_nonempty with empty|ne
    · change (tiles Z P ∩ tiles Z R).card≤2
      simp [empty,tiles]
    let z := R.min' ne
    have zR : z∈F \ before F x := R.min'_mem ne
    obtain ⟨zF,no⟩ := mem_sdiff.mp zR
    have bound : hits Z univ z≤2 := (hits_all).trans_le (low z zF)
    refine (card_le_card ?_).trans bound
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    obtain ⟨y,yP,ey⟩ := tiles_mem.mp hi
    obtain ⟨w,wR,ew⟩ := tiles_mem.mp hj
    have beforeY : z∉before F y := (same x xP y yP) ▸ no
    have le : y≤z := by
      by_contra! bad
      exact beforeY (mem_filter.mpr ⟨zF,bad⟩)
    exact mem_filter.mpr ⟨mem_univ _,touch_between le (R.min'_le w wR) ey ew⟩

theorem tiles_boundary (same : together F P)
    (low : ∀ z∈F, count Z z 19 ≤ 2) :
    (tiles Z P ∩ tiles Z F).card≤4 := by
  rcases P.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · simp [empty,tiles]
  obtain ⟨left,right⟩ := tiles_adjacent same hx low
  have sub : tiles Z P ∩ tiles Z F ⊆
      (tiles Z P ∩ tiles Z (before F x)) ∪ (tiles Z P ∩ tiles Z (F \ before F x)) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨z,zF,tz⟩ := tiles_mem.mp b
    by_cases yes : z∈before F x
    · exact mem_union_left _ (mem_inter.mpr ⟨a,tiles_mem.mpr ⟨z,yes,tz⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨a,tiles_mem.mpr
        ⟨z,mem_sdiff.mpr ⟨zF,yes⟩,tz⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add left right))

theorem tiles_safe (safe : i∉tiles Z F) (tx : touch Z i x) (ty : touch Z i y) :
    before F x=before F y := by
  ext z
  simp only [before,mem_filter]
  constructor
  · intro e
    refine ⟨e.1,?_⟩
    by_contra! no
    exact safe (tiles_mem.mpr ⟨z,e.1,touch_between no e.2.le ty tx⟩)
  · intro e
    refine ⟨e.1,?_⟩
    by_contra! no
    exact safe (tiles_mem.mpr ⟨z,e.1,touch_between no e.2.le tx ty⟩)

theorem tiles_vanish {I : Finset (Fin n)} (inside : I⊆tiles Z P)
    (safe : ∀ i∈I,i∉tiles Z F) (diff : ∀ y∈P, before F x≠before F y) :
    ∀ i∈I, ¬touch Z i x := by
  intro i hi tx
  obtain ⟨y,hy,ty⟩ := tiles_mem.mp (inside hi)
  exact diff y hy (tiles_safe (safe i hi) tx ty)

theorem hit_union_left {I J : Finset (Fin n)} (zero : ∀ i∈J, ¬touch Z i x) :
    hits Z (I ∪ J) x = hits Z I x := by
  have e : (I∪J).filter (fun i => touch Z i x) = I.filter (fun i => touch Z i x) := by
    ext i
    simp only [mem_filter,mem_union]
    exact ⟨fun s => ⟨s.1.resolve_right (fun h => zero i h s.2),s.2⟩,
      fun s => ⟨Or.inl s.1,s.2⟩⟩
  rw [hits,e,hits]

#print axioms tiles_boundary
#print axioms tiles_safe
#print axioms tiles_vanish
end PalletLoading.Central.Columns
