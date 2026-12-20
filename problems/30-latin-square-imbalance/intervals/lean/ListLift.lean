import Magic
import Density

/-!
# Lifting an integer list of patterns all the way to a Latin square

A list is indexed by the symbols. The same pattern may appear in
many positions. All hypotheses are on the list, the rank intervals and
the marked row groups. No partial table or matchings are inputs.
-/

namespace Balance.Groups
open Finset

variable {n t b : ℕ} {ι : Type} [DecidableEq ι]

structure Recipe (n t b : ℕ) (ι : Type) [DecidableEq ι] where
  tagAt : Fin n → ι
  slot : ι → Fin t → Fin b
  injective : ∀ a, Function.Injective (slot a)
  start : Fin b → ℕ
  width : Fin b → ℕ
  odd : ∀ l, width l % 2 = 1
  large : ∀ l, 101 ≤ width l
  fits : ∀ l, start l + width l ≤ n
  separated : ∀ l k, l < k → start l + width l ≤ start k
  copies : ∀ u, 100 ≤ size tagAt (tagAt u)
  margin : ∀ i l, size (fun u => slot (tagAt u) i) l = width l

namespace Recipe

variable (D : Recipe n t b ι)

def which (i : Fin t) (u : Fin n) := D.slot (D.tagAt u) i

def cell (i : Fin t) (l : Fin b) := univ.filter (fun u => D.which i u = l)

def center (i : Fin t) (a : ι) : ℤ :=
  (D.start (D.slot a i):ℤ) + (D.width (D.slot a i)/2 : ℕ)

def score [Fintype ι] (i j : Fin t) : ℤ :=
  ∑ a, (size D.tagAt a:ℤ) * |D.center i a - D.center j a|

lemma band_exists (i : Fin t) (l : Fin b) :
    Nonempty (Band (D.cell i l) D.tagAt (D.width l)) := by
  refine make_band _ _ (D.large l) (D.odd l) (D.margin i l) ?_ D.copies
  intro a ha u hu
  have h := (mem_filter.mp ha).2
  unfold which at h
  exact mem_filter.mpr ⟨mem_univ _,by simp only [which,hu,h]⟩

lemma indices (S : Finset (Fin n)) (g : Fin n → Fin t)
    (room : ∀ i l, #{r ∈ S | g r = i} ≤ D.width l) :
    ∃ v : Fin n → ℕ, (∀ r l, v r < D.width l) ∧
      ∀ r ∈ S, ∀ u ∈ S, g r = g u → v r = v u → r = u := by
  classical
  let R (i) := S.filter fun r => g r = i
  let v (r) := if hr : r ∈ R (g r) then
    ((R (g r)).equivFin ⟨r,hr⟩).val else 0
  have hv (i r) (h : r ∈ R i) : v r = ((R i).equivFin ⟨r,h⟩).val := by
    have hi : g r = i := (mem_filter.mp h).2
    subst i
    exact dif_pos h
  refine ⟨v,fun r l => ?_,?_⟩
  · unfold v
    split
    · exact Nat.lt_of_lt_of_le (Fin.isLt _) (room (g r) l)
    · have := D.large l; omega
  · intro r hr u hu h e
    have h1 : r ∈ R (g u) := mem_filter.mpr ⟨hr,h⟩
    have h2 : u ∈ R (g u) := mem_filter.mpr ⟨hu,rfl⟩
    rw [hv _ _ h1,hv _ _ h2] at e
    exact congrArg Subtype.val ((R (g u)).equivFin.injective (Fin.ext e))

variable [Fintype ι]

theorem latin (S : Finset (Fin n)) (g : Fin n → Fin t)
    (room : ∀ i l, #{r ∈ S | g r = i} ≤ D.width l) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      ∀ r ∈ S, ∀ u ∈ S, g r ≠ g u → (layoutOf hL).D r u = D.score (g r) (g u) := by
  classical
  let data (i l) := Classical.choice (D.band_exists i l)
  obtain ⟨v,hv,hpair⟩ := D.indices S g room
  let ix (r : Fin n) (l : Fin b) : Fin (D.width l) := ⟨v r,hv r l⟩
  let raw (i : Fin t) (r u : Fin n) (l : Fin b) := (data i l).put (ix r l) u
  let pos (r u : Fin n) : Fin n :=
    let l := D.which (g r) u
    ⟨D.start l + (raw (g r) r u l).val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) (D.fits _)⟩
  have hp (r u : Fin n) (i l) (hi : g r = i) (hl : D.which i u = l) :
      (pos r u).val = D.start l + (raw i r u l).val := by
    subst i
    subst l
    rfl
  have lo (r u : Fin n) :
      D.start (D.which (g r) u) ≤ (pos r u).val := Nat.le_add_right _ _
  have up (r u : Fin n) :
      (pos r u).val < D.start (D.which (g r) u) + D.width (D.which (g r) u) :=
    Nat.add_lt_add_left (Fin.isLt _) _
  have ord (r u t' w : Fin n) (hl : D.which (g r) u < D.which (g t') w) :
      (pos r u).val < (pos t' w).val :=
    Nat.lt_of_lt_of_le (up _ _) ((D.separated _ _ hl).trans (lo _ _))
  have same (r u t' w : Fin n) (h : pos r u = pos t' w) :
      D.which (g r) u = D.which (g t') w := by
    rcases lt_trichotomy (D.which (g r) u) (D.which (g t') w) with hl|e|hl
    · have := ord _ _ _ _ hl; rw [h] at this; omega
    · exact e
    · have := ord _ _ _ _ hl; rw [h] at this; omega
  have row (r : Fin n) : Function.Injective (pos r) := by
    intro u w e
    have he := same r u r w e
    have hv' := congrArg Fin.val e
    rw [hp _ _ _ _ rfl he,hp _ _ _ _ rfl rfl] at hv'
    apply (data (g r) (D.which (g r) w)).row (ix r _)
      (show u ∈ D.cell _ _ from mem_filter.mpr ⟨mem_univ _,he⟩)
      (show w ∈ D.cell _ _ from mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact Fin.ext (Nat.add_left_cancel hv')
  let p : Rows n := fun r => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (row r))
  have hLatin : PartialLatin p S := by
    intro u r hr z hz he
    change pos r u = pos z u at he
    have e : g r = g z := D.injective _ (same _ _ _ _ he)
    have he' := congrArg Fin.val he
    rw [hp r u _ _ e rfl,hp z u _ _ rfl rfl] at he'
    have hj : u ∈ D.cell (g z) (D.which (g z) u) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hi : ix r (D.which (g z) u) = ix z (D.which (g z) u) :=
      (data _ _).col u hj (Fin.ext (Nat.add_left_cancel he'))
    exact hpair r hr z hz e (congrArg Fin.val hi)
  refine realize S p hLatin D.tagAt (fun r a => D.center (g r) a)
    (fun r u => g r ≠ g u) ?_ ?_
  · intro r _ a
    let l := D.slot a (g r)
    let J := univ.filter (fun u => D.tagAt u = a)
    have hcell (u) (h : u ∈ J) : D.which (g r) u = l := by
      simp only [which,(mem_filter.mp h).2,l]
    have hsub : (D.cell (g r) l).filter (fun u => D.tagAt u = a) = J := by
      ext u
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hcell u h⟩,(mem_filter.mp h).2⟩⟩
    have hc := (data (g r) l).centered (ix r l) a
    rw [← sum_filter,hsub] at hc
    have he (u) (hu : u ∈ J) :
        ((p r u).val:ℤ) = ((raw (g r) r u l).val:ℤ) - (D.width l/2:ℕ) + D.center (g r) a := by
      change ((pos r u).val:ℤ) = _
      rw [hp _ _ _ _ rfl (hcell u hu),Nat.cast_add]
      unfold center
      unfold l
      ring
    rw [sum_congr rfl he,sum_add_distrib]
    change (∑ u ∈ J, ((((data (g r) l).put (ix r l) u).val : ℤ) - (D.width l/2:ℕ))) + _ = _
    rw [hc,zero_add,sum_const,nsmul_eq_mul]
  · intro r _ u _ ne a
    have hne : D.slot a (g r) ≠ D.slot a (g u) := fun e => ne (D.injective a e)
    rcases lt_or_gt_of_ne hne with h|h
    · left; intro k hk
      exact (ord r k u k (by simpa only [which,(mem_filter.mp hk).2] using h)).le
    · right; intro k hk
      exact (ord u k r k (by simpa only [which,(mem_filter.mp hk).2] using h)).le

/-- The finite input to the density theorem involves only patterns, widths,
multiplicities, group sizes and integer target scores. -/
theorem failure_bound (S : Finset (Fin n)) (g : Fin n → Fin t)
    (E : Fin t → Finset (Fin t)) (m d : ℕ) (hwidth : ∀ l, m ≤ D.width l)
    (hm : ∀ k, #{i ∈ S | g i = k} ≤ m) (hE : ∀ k, #(E k) ≤ d)
    (hs : ∀ i j, i ≠ j → j ∉ E i → D.score i j = low n ∨ D.score i j = low n+2) :
    ∃ L : Fin n → Fin n → Fin n, ∃ hL : IsLatin L,
      2 * failures (layoutOf hL) ≤ 2*n*(n-S.card) + n*((d+1)*m) := by
  obtain ⟨L,hL,h⟩ := D.latin S g (fun i l => (hm i).trans (hwidth l))
  refine ⟨L,hL,exceptions _ S g E m d hm hE ?_⟩
  intro i hi j hj ha
  have ne : g i ≠ g j := fun e => ha (mem_insert.mpr (Or.inl e.symm))
  rw [h i hi j hj ne]
  exact hs _ _ ne (fun he => ha (mem_insert.mpr (Or.inr he)))

end Recipe
end Balance.Groups
