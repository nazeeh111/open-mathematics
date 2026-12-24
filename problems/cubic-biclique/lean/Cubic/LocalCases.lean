import Cubic.Facts

/-!
# Which triangle vertices can be removed?

A shared edge of two triangles gives a removable endpoint, unless the
four vertices form a complete component. In the remaining case, when
no single vertex is removable, each triangle has a neighbour on another
triangle. We remove the endpoints of an edge joining two such triangles.
-/

namespace Cubic.Edges
open Finset
variable {V : Type*} [DecidableEq V] {E : Edges V}

namespace TriangleCases

private theorem drop_reorder (E : Edges V) (w t : V) :
    (E.drop w).drop t = (E.drop t).drop w := by
  ext e
  simp [drop, and_assoc, and_comm, and_left_comm]

/-- An edge lies in at most one triangle. -/
private def Single (E : Edges V) : Prop :=
  ∀ ⦃w a b c⦄, E.Adj w a → E.Adj w b → E.Adj a b → E.Adj w c → E.Adj a c → b = c

variable [Fintype V]

private theorem neighbors (hd : ∀ u, (E.nbr u).card ≤ 3) {u a b c v : V}
    (ha : E.Adj u a) (hb : E.Adj u b) (hc : E.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hv : E.Adj u v) :
    v = a ∨ v = b ∨ v = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ E.nbr u := by
    simp [insert_subset_iff, ha, hb, hc]
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_not_mem (by simp [hab, hac]), card_pair hbc]
  have hset := eq_of_subset_of_card_le hsub ((hd u).trans_eq hcard.symm)
  have h := mem_nbr.mpr hv
  rw [← hset] at h
  simpa only [mem_insert, mem_singleton] using h

/-- A complete set of four vertices has no edges to the rest of the graph. -/
private theorem four_of_complete (hd : ∀ u, (E.nbr u).card ≤ 3)
    {D : Finset V} (hD : D.card = 4)
    (h : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → E.Adj u v) : E.Four D := by
  refine ⟨hD, fun u hu v => ?_⟩
  have hsub : D.erase u ⊆ E.nbr u := by
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact mem_nbr.mpr (h u hu x hx hne.symm)
  have hset := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem hu, hD]
    exact hd u)
  rw [← mem_nbr, ← hset, mem_erase, and_comm, ne_comm]

private theorem four_clique (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    {w a b c : V} (hwa : E.Adj w a) (hwb : E.Adj w b) (hab : E.Adj a b)
    (hwc : E.Adj w c) (hac : E.Adj a c) (hbc : E.Adj b c) :
    E.Four {w, a, b, c} := by
  apply four_of_complete hd
  · rw [card_insert_of_not_mem (by simp [hwa.ne he, hwb.ne he, hwc.ne he]),
        card_insert_of_not_mem (by simp [hab.ne he, hac.ne he]), card_pair (hbc.ne he)]
  intro x hx y hy hxy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | apply Adj.symm; assumption

/-- If a triangle at x survives deleting its neighbour w, it must use
every other neighbour of x, including a. -/
private theorem surviving_tip (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    {w x a : V} (hxw : E.Adj x w) (hxa : E.Adj x a) (haw : a ≠ w)
    (h : (E.drop w).Tri x) : ∃ z, z ≠ w ∧ E.Adj x z ∧ E.Adj a z := by
  obtain ⟨y, z, hxy, hxz, hyz⟩ := h
  obtain ⟨hxy', _, hyw⟩ := adj_drop.mp hxy
  obtain ⟨hxz', _, hzw⟩ := adj_drop.mp hxz
  have hyz' := (adj_drop.mp hyz).1
  rcases neighbors hd hxw hxy' hxz' hyw.symm hzw.symm (hyz'.ne he) hxa with h | h | h
  · exact (haw h).elim
  · exact ⟨z, hzw, hxz', by rw [h]; exact hyz'⟩
  · exact ⟨y, hyw, hxy', by rw [h]; exact hyz'.symm⟩

/-- In two triangles wab and wac without edge bc, the only common
neighbour of a and b is w. -/
private theorem no_other_tip (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    {w a b c : V} (hwa : E.Adj w a) (hwb : E.Adj w b) (hab : E.Adj a b)
    (hwc : E.Adj w c) (hac : E.Adj a c) (hne : b ≠ c) (hbc : ¬ E.Adj b c)
    {z : V} (hzw : z ≠ w) (haz : E.Adj a z) (hbz : E.Adj b z) : False := by
  rcases neighbors hd hwa.symm hab hac (hwb.ne he) (hwc.ne he) hne haz with h | h | h
  · exact hzw h
  · exact hbz.ne he h.symm
  · exact hbc (h ▸ hbz)

private theorem shared_clear (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    {w a b c : V} (hwa : E.Adj w a) (hwb : E.Adj w b) (hab : E.Adj a b)
    (hwc : E.Adj w c) (hac : E.Adj a c) (hne : b ≠ c) (hbc : ¬ E.Adj b c) :
    E.Clear w := by
  intro x hx htri
  rcases neighbors hd hwa hwb hwc (hab.ne he) (hac.ne he) hne hx with rfl | rfl | rfl
  · obtain ⟨z, hzw, haz, hbz⟩ :=
      surviving_tip he hd hwa.symm hab (hwb.ne he).symm htri
    exact no_other_tip he hd hwa hwb hab hwc hac hne hbc hzw haz hbz
  · obtain ⟨z, hzw, hbz, haz⟩ :=
      surviving_tip he hd hwb.symm hab.symm (hwa.ne he).symm htri
    exact no_other_tip he hd hwa hwb hab hwc hac hne hbc hzw haz hbz
  · obtain ⟨z, hzw, hcz, haz⟩ :=
      surviving_tip he hd hwc.symm hac.symm (hwa.ne he).symm htri
    exact no_other_tip he hd hwa hwc hac hwb hab hne.symm (fun h => hbc h.symm) hzw haz hcz

private theorem single_of_no_clear (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    (hn : ¬ ∃ w, E.Tri w ∧ E.Clear w) (hf : ¬ ∃ D, E.Four D) : Single E := by
  intro w a b c hwa hwb hab hwc hac
  by_contra hne
  by_cases hbc : E.Adj b c
  · exact hf ⟨_, four_clique he hd hwa hwb hab hwc hac hbc⟩
  · exact hn ⟨w, ⟨a, b, hwa, hwb, hab⟩, shared_clear he hd hwa hwb hab hwc hac hne hbc⟩

/-- In the absence of shared edges, removing w clears every triangle
through one of the two other vertices of wab. -/
private theorem clears_tip (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    (hs : Single E) {w a b : V} (hwa : E.Adj w a) (hwb : E.Adj w b) (hab : E.Adj a b) :
    ¬ (E.drop w).Tri a := by
  intro h
  obtain ⟨z, hzw, haz, hbz⟩ := surviving_tip he hd hwa.symm hab (hwb.ne he).symm h
  exact hzw (hs hab haz hbz hwa.symm hwb.symm)

/-- A root that is not clear has an edge to a second triangle.
The endpoints have no common neighbour. -/
private theorem external (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    (hs : Single E) (hn : ¬ ∃ w, E.Tri w ∧ E.Clear w) {w : V} (hw : E.Tri w) :
    ∃ t, E.Adj w t ∧ E.Tri t ∧ ∀ x, E.Adj w x → E.Adj t x → False := by
  have h : ∃ t, E.Adj w t ∧ (E.drop w).Tri t := by
    by_contra hnone
    exact hn ⟨w, hw, fun t hwt ht => hnone ⟨t, hwt, ht⟩⟩
  obtain ⟨t, hwt, ht⟩ := h
  exact ⟨t, hwt, ht.mono (drop_sub E w), fun x hwx htx => clears_tip he hd hs hwt hwx htx ht⟩

/-- For an edge not in a triangle, the remaining neighbours on each
side are precisely the two mates of the triangle on that side. -/
private theorem wing_info (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    (hs : Single E) {w t : V} (hw : E.Tri w) (hwt : E.Adj w t)
    (hsep : ∀ x, E.Adj w x → E.Adj t x → False) :
    (∀ u ∈ E.wing w t, E.Tri u) ∧
    (∀ u ∈ E.wing w t, ∀ v ∈ E.wing w t, u ≠ v → E.Adj u v) ∧
    (∀ u ∈ E.wing w t, ¬ (E.drop w).Tri u) := by
  obtain ⟨a, b, hwa, hwb, hab⟩ := hw
  have hta : t ≠ a := fun h => hsep b hwb (by rw [h]; exact hab)
  have htb : t ≠ b := fun h => hsep a hwa (by rw [h]; exact hab.symm)
  have side (x) (hx : x ∈ E.wing w t) : x = a ∨ x = b := by
    obtain ⟨hxt, hxw⟩ := mem_wing.mp hx
    exact (neighbors hd hwt hwa hwb hta htb (hab.ne he) hxw).resolve_left hxt
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases side u hu with rfl | rfl
    · exact ⟨w, b, hwa.symm, hab, hwb⟩
    · exact ⟨w, a, hwb.symm, hab.symm, hwa⟩
  · intro u hu v hv hne
    rcases side u hu with rfl | rfl <;> rcases side v hv with rfl | rfl
    · exact (hne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hne rfl).elim
  · intro u hu
    rcases side u hu with rfl | rfl
    · exact clears_tip he hd hs hwa hwb hab
    · exact clears_tip he hd hs hwb hwa hab.symm

private theorem tri_closed (he : E.Simple) (hd : ∀ u, (E.nbr u).card ≤ 3)
    (hs : Single E) (hn : ¬ ∃ w, E.Tri w ∧ E.Clear w) :
    ∀ u v, E.Tri u → E.Adj u v → E.Tri v := by
  intro u v hu huv
  obtain ⟨t, hut, ht, hsep⟩ := external he hd hs hn hu
  by_cases hvt : v = t
  · exact hvt.symm ▸ ht
  · exact (wing_info he hd hs hu hut hsep).1 v (mem_wing.mpr ⟨hvt, huv⟩)

end TriangleCases

open TriangleCases
variable [Fintype V]

/-- A subcubic graph containing a triangle admits a single deletion,
a complete four-vertex component, or a simultaneous deletion. -/
theorem cases_of_tri (he : E.Simple) (hd : ∀ u, E.deg u ≤ 3)
    (hex : ∃ u, E.Tri u) :
    (∃ w, E.Tri w ∧ E.Clear w) ∨ (∃ D, E.Four D) ∨ (∃ w t, E.Pair w t) := by
  have hnbr (u) : (E.nbr u).card ≤ 3 := (card_nbr he u).trans_le (hd u)
  by_cases hn : ∃ w, E.Tri w ∧ E.Clear w
  · exact Or.inl hn
  by_cases hf : ∃ D, E.Four D
  · exact Or.inr (Or.inl hf)
  have hs : Single E := single_of_no_clear he hnbr hn hf
  obtain ⟨w, hw⟩ := hex
  obtain ⟨t, hwt, ht, hsep⟩ := external he hnbr hs hn hw
  obtain ⟨_, hl, hcl⟩ := wing_info he hnbr hs hw hwt hsep
  obtain ⟨_, hr, hcr⟩ := wing_info he hnbr hs ht hwt.symm (fun x h₁ h₂ => hsep x h₂ h₁)
  refine Or.inr (Or.inr ⟨w, t, hwt, hw, ht, ?_, hl, hr, tri_closed he hnbr hs hn, ?_⟩)
  · refine disjoint_left.mpr fun x hx hy => ?_
    exact hsep x (mem_wing.mp hx).2 (mem_wing.mp hy).2
  · intro u hu h
    rcases mem_union.mp hu with hu | hu
    · exact hcl u hu (h.mono (drop_sub _ _))
    · rw [drop_reorder] at h
      exact hcr u hu (h.mono (drop_sub _ _))

end Cubic.Edges
