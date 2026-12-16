import Direct.PredicateTests

/-! Two families, one primary table, and a predicate-independent list
of candidate messages for each small collection of rows. -/

open Finset Direct.Coding Direct.Parity
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints

variable {m N J h g len l t K e T a z budget : ℕ}

abbrev Tag (g : ℕ) := Fin (2*g) ⊕ Fin (2*g)
abbrev Key (g len h : ℕ) := Row (Tag g) (Fin len) (Fin (8*h))
abbrev Primary (N g h len : ℕ) :=
  Count.Draw (Fin N) (Fin (2*g)) (Fin (8*h)) (Fin len) (Fin (8*h))

def part (f : Fin (2*g) → Tag g) (M : Finset (Key g len h)) :
    Finset (Row (Fin (2*g)) (Fin len) (Fin (8*h))) :=
  univ.filter fun r => (f r.1,r.2) ∈ M

theorem part_count (f : Fin (2*g) → Tag g) (inj : Function.Injective f)
    (M : Finset (Key g len h)) : (part f M).card ≤ M.card := by
  let c := fun r : Row (Fin (2*g)) (Fin len) (Fin (8*h)) => (f r.1,r.2)
  have one : Function.Injective c := by
    intro x y eq
    exact Prod.ext (inj (congrArg Prod.fst eq)) (congrArg (fun z : Key g len h => z.2) eq)
  have sub : (part f M).image c ⊆ M := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp hx).2
  simpa only [card_image_of_injective _ one] using card_le_card sub

variable (E : Hom m N) (d : Primary N g h len) (p : Family N J h g)
  (M : Finset (Key g len h))

def rows : Entries (Tag g) (Fin len) (Fin (8*h)) m :=
  Sum.elim (fun b x => d.2 ((Count.sampled E d).word b x))
    (fun b x => d.2 (measure (p b) (E x)))

def lists : Lists h g :=
  fun i => bags d.2 (Scheme.slice (part Sum.inr M) i)

def heavy (budget : ℕ) : Finset (Fin (2*g)) :=
  univ.filter fun i => budget < (Scheme.slice (part Sum.inr M) i).card

theorem primary_pass {b : Fin (2*g)} {x : Word m}
    (ok : allowed (rows E d p) M (.inl b) x) :
    (Count.sampled E d).allows (part Sum.inl M) b x := by
  exact fun j => mem_filter.mpr ⟨mem_univ _,ok j⟩

theorem in_bag {I L A : Type} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [DecidableEq A] {table : (I → Bit) → L → A}
    {mask : Finset (L × A)} {w : I → Bit} (ok : ∀ j, (j,table w j) ∈ mask) :
    w ∈ bags table mask :=
  mem_filter.mpr ⟨mem_univ _,ok⟩

theorem parity_pass {b : Fin (2*g)} {x : Word m}
    (ok : allowed (rows E d p) M (.inr b) x) : admits E p (lists d M) b x := by
  refine in_bag (fun j => ?_)
  exact (Scheme.named_mask _ _ _).mpr (mem_filter.mpr ⟨mem_univ _,ok j⟩)

theorem not_heavy (limit : ListBound d.2 budget T) :
    ∀ i ∉ heavy M budget, (lists d M i).card ≤ T := by
  intro i hi
  apply limit
  exact le_of_not_gt fun bad => hi (mem_filter.mpr ⟨mem_univ _,bad⟩)

theorem few_heavy (small : M.card ≤ K) (cap : K ≤ g*budget) (positive : 0 < budget) :
    (heavy M budget).card ≤ g := by
  have bound : (heavy M budget).card * budget ≤ (part Sum.inr M).card :=
    Scheme.block_count _
  exact Nat.le_of_mul_le_mul_right (bound.trans ((part_count Sum.inr Sum.inr_injective M).trans
    (small.trans cap))) positive

def Predicts (l t : ℕ) (L : Hom J m) :=
  ∃ (c : Fin J → Fin N) (P : Hom J N),
    Consistent ((Count.sampled E d).allows (part Sum.inl M)) E (centers E c) L P l t

theorem predicted (code : Shape E l) (radius : 0 < l)
    (links : (Count.sampled E d).Links K e t J) (erasures : 128*e ≤ N)
    (small : M.card ≤ K) : ∃ L : Hom J m, Predicts E d M l t L := by
  obtain ⟨Z,c,f,few,paths⟩ := links _ ((part_count Sum.inl Sum.inl_injective M).trans small)
  have path : Paths E ((Count.sampled E d).allows (part Sum.inl M)) c f Z t := paths
  obtain ⟨L,Q,ok⟩ := predict_all code radius ((Nat.mul_le_mul_left 128 few).trans erasures) path
  exact ⟨L,c,Q,ok⟩

set_option maxHeartbeats 800000 in
theorem candidates {L : Hom J m} (witness : Predicts E d M l t L)
    (rank : ¬failure E p) (limit : ListBound d.2 budget T)
    (cap : K ≤ g*budget) (positive : 0 < budget) (small : M.card ≤ K)
    {F : Type} {pred : F → Word m → Prop} {inputs : F → Finset (Fin m)}
    (width : Scope pred inputs a) (room : amount J h l t a T + rounds J ≤ z)
    (fits : 2^(4*T) ≤ z) (cover : ∀ u, ∃ r ∈ M, r ∈ members (rows E d p) pred z u) :
    ∃ y, ∀ c, pred c (L y) := by
  obtain ⟨c,Q,ok⟩ := witness
  by_contra no
  obtain ⟨D,S,U,hd,hs,hu,_,impossible⟩ :=
    joint_witness rank ok width (lists d M) (few_heavy M small cap positive)
      (not_heavy d M limit) no
  have total : ((D.image Sum.inl ∪ S.image Sum.inr) : Finset (Tag g)).card ≤ z :=
    (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans hd)
      (card_image_le.trans hs)).trans room)
  obtain ⟨x,good,sat⟩ := passes _ _ M cover _ U total (hu.trans fits)
  exact impossible ⟨x,fun b hb => primary_pass E d p M
    (good _ (mem_union_left _ (mem_image_of_mem _ hb))),
    fun b hb => parity_pass E d p M (good _ (mem_union_right _ (mem_image_of_mem _ hb))),sat⟩

end Direct.Constraints
