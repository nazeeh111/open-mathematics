import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace IrvingLeather.CutCount

variable {E : Type*} [PartialOrder E] [Fintype E]

def incomparable (x y : E) := ¬x ≤ y ∧ ¬y ≤ x

def antichain (s : Finset E) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → incomparable x y

open scoped BigOperators

noncomputable def choices : Finset (Finset E) := by
  classical
  exact Finset.univ.filter antichain

omit [Fintype E] in
/-- Every two-element antichain incident with x is determined by its other
endpoint, which must be incomparable with x. -/
private theorem incidentBound [DecidableEq E] (x : E) (pairs : Finset (Finset E))
    (hp : ∀ s ∈ pairs, antichain s ∧ s.card = 2)
    (neighbors : ∃ t : Finset E, t.card ≤ 2 ∧ ∀ y, incomparable x y → y ∈ t) :
    (pairs.filter (fun s => x ∈ s)).card ≤ 2 := by
  classical
  obtain ⟨t, ht, cover⟩ := neighbors
  calc
    _ ≤ (t.image (fun y => ({x,y} : Finset E))).card := by
      apply Finset.card_le_card
      intro s hs
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hs
      obtain ⟨ha,h2⟩ := hp _ hs
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with eq | eq
      · subst a
        exact Finset.mem_image.mpr ⟨b,cover _ (ha _ (by simp) _ (by simp) hab),rfl⟩
      · subst b
        exact Finset.mem_image.mpr ⟨a,cover _ (ha _ (by simp) _ (by simp) hab.symm),
          Finset.pair_comm _ _⟩
    _ ≤ _ := Finset.card_image_le
    _ ≤ _ := ht

theorem antichainCount (size : Fintype.card E ≤ 12)
    (width : ∀ s : Finset E, antichain s → s.card ≤ 2)
    (neighbors : ∀ x : E, ∃ t : Finset E, t.card ≤ 2 ∧ ∀ y, incomparable x y → y ∈ t) :
    (choices (E := E)).card ≤ 25 := by
  classical
  let pairs := choices.filter (fun s : Finset E => s.card = 2)
  have hp (s : Finset E) (hs : s ∈ pairs) : antichain s ∧ s.card = 2 := by
    simpa [pairs, choices] using hs
  have incidence : 2 * pairs.card = ∑ x : E, (pairs.filter (fun s => x ∈ s)).card := by
    calc
      _ = ∑ s ∈ pairs, s.card := by
        have eq := Finset.sum_congr (s₁ := pairs) rfl (fun s hs => (hp s hs).2)
        simpa [Nat.mul_comm] using eq.symm
      _ = ∑ s ∈ pairs, ∑ x : E, if x ∈ s then 1 else 0 := by simp [← Finset.sum_filter]
      _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_filter]
  have pairBound : pairs.card ≤ Fintype.card E := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset E))
      (fun x _ => incidentBound x pairs hp (neighbors x))
    rw [← incidence] at h
    simp at h
    omega
  let singles := (Finset.univ : Finset E).image (fun x => ({x} : Finset E))
  have incl : choices ⊆ insert ∅ (singles ∪ pairs) := by
    intro s hs
    have ha : antichain s := by simpa [choices] using hs
    have hw := width s ha
    rcases Nat.lt_or_ge s.card 2 with h | h
    · by_cases z : s.card = 0
      · simp [Finset.card_eq_zero.mp z]
      · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
        simp [singles]
    · have p : s ∈ pairs := Finset.mem_filter.mpr ⟨hs,by omega⟩
      simp [p]
  have u := Finset.card_union_le singles pairs
  have ins := Finset.card_insert_le (∅ : Finset E) (singles ∪ pairs)
  have one : singles.card ≤ Fintype.card E := Finset.card_image_le.trans_eq Finset.card_univ
  have c := Finset.card_le_card incl
  omega

def lower (s : Finset E) := ∀ x ∈ s, ∀ y, y ≤ x → y ∈ s

noncomputable def ideals : Finset (Finset E) := by
  classical
  exact Finset.univ.filter lower

theorem idealCount (size : Fintype.card E ≤ 12)
    (width : ∀ s : Finset E, antichain s → s.card ≤ 2)
    (neighbors : ∀ x : E, ∃ t : Finset E, t.card ≤ 2 ∧ ∀ y, incomparable x y → y ∈ t) :
    (ideals (E := E)).card ≤ 25 := by
  classical
  let maxima := fun s : Finset E => s.filter (Maximal (· ∈ s))
  have inMax (s : Finset E) (x : E) : x ∈ maxima s ↔ Maximal (· ∈ s) x := by
    simp only [maxima, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.1,h⟩⟩
  have anti (s : Finset E) : antichain (maxima s) := by
    intro x hx y hy ne
    have mx := (inMax s x).mp hx
    have my := (inMax s y).mp hy
    exact ⟨fun h => ne (le_antisymm h (mx.2 my.1 h)),
      fun h => ne (le_antisymm (my.2 mx.1 h) h)⟩
  have recover (s : Finset E) (hs : lower s) (x : E) :
      x ∈ s ↔ ∃ y ∈ maxima s, x ≤ y := by
    constructor
    · intro hx
      let above := s.filter (fun y => x ≤ y)
      let down := fun y : E => s.filter (fun t => t ≤ y)
      obtain ⟨y,hy,best⟩ := above.exists_max_image (fun y => (down y).card)
        ⟨x, Finset.mem_filter.mpr ⟨hx,le_rfl⟩⟩
      obtain ⟨ys,xy⟩ := Finset.mem_filter.mp hy
      refine ⟨y,(inMax s y).mpr ⟨ys,?_⟩,xy⟩
      intro z zs yz
      by_contra back
      have sub : down y ⊂ down z := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
        · intro t ht
          obtain ⟨ts,ty⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨ts, ty.trans yz⟩
        · intro eq
          have hz : z ∈ down z := Finset.mem_filter.mpr ⟨zs,le_rfl⟩
          rw [← eq] at hz
          exact back (Finset.mem_filter.mp hz).2
      exact (not_lt_of_ge (best z (Finset.mem_filter.mpr ⟨zs,xy.trans yz⟩))) (Finset.card_lt_card sub)
    · rintro ⟨y,hy,le⟩
      exact hs y ((inMax s y).mp hy).1 x le
  apply le_trans _ (antichainCount size width neighbors)
  apply Finset.card_le_card_of_injOn maxima
  · intro s _
    simpa [choices] using anti s
  · intro s hs t ht eq
    ext x
    rw [recover s (by simpa [ideals] using hs), recover t (by simpa [ideals] using ht), eq]

#print axioms idealCount
#print axioms antichainCount

end IrvingLeather.CutCount
