import Cubic.Pattern

/-! Edge counts and neighbourhoods after deleting a vertex. -/
namespace Cubic.Edges
open Finset
variable {V : Type*} [DecidableEq V] {E F : Edges V} {u v w : V}

omit [DecidableEq V] in
theorem Simple.mono (he : E.Simple) (hf : F ⊆ E) : F.Simple := by
  intro e h
  exact ⟨(he e (hf h)).1, fun a => (he e (hf h)).2 (hf a)⟩

omit [DecidableEq V] in
theorem Adj.symm (h : E.Adj u v) : E.Adj v u := Or.symm h

omit [DecidableEq V] in
theorem Adj.ne (h : E.Adj u v) (he : E.Simple) : u ≠ v := by
  rcases h with h | h
  · exact (he _ h).1
  · exact (he _ h).1.symm

omit [DecidableEq V] in
theorem Adj.mono (h : E.Adj u v) (hsub : E ⊆ F) : F.Adj u v :=
  Or.imp (fun a => hsub a) (fun a => hsub a) h

omit [DecidableEq V] in
theorem Tri.mono (h : E.Tri u) (hsub : E ⊆ F) : F.Tri u := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,h₁.mono hsub,h₂.mono hsub,h₃.mono hsub⟩

theorem drop_sub (E : Edges V) (u : V) : E.drop u ⊆ E := filter_subset _ _

theorem Simple.drop (he : E.Simple) (u : V) : (E.drop u).Simple := he.mono (drop_sub E u)

@[simp] theorem mem_drop {e : V × V} :
    e ∈ E.drop w ↔ e ∈ E ∧ e.1 ≠ w ∧ e.2 ≠ w := mem_filter

@[simp] theorem adj_drop : (E.drop w).Adj u v ↔ E.Adj u v ∧ u ≠ w ∧ v ≠ w := by
  simp only [Adj, mem_drop]
  tauto

theorem tri_drop_ne (h : (E.drop w).Tri v) : v ≠ w := by
  obtain ⟨a,_,ha,_⟩ := h
  exact (adj_drop.mp ha).2.1

theorem Adj.pos (h : E.Adj u v) : 0 < E.deg u := by
  apply card_pos.mpr
  rcases h with h | h
  · exact ⟨(u,v),mem_filter.mpr ⟨h,Or.inl rfl⟩⟩
  · exact ⟨(v,u),mem_filter.mpr ⟨h,Or.inr rfl⟩⟩

theorem deg_mono (hf : F ⊆ E) (u : V) : F.deg u ≤ E.deg u :=
  card_le_card (filter_subset_filter _ hf)

theorem card_drop (E : Edges V) (w : V) : (E.drop w).card + E.deg w = E.card := by
  have h := filter_card_add_filter_neg_card_eq_card (s := E) (fun e => e.1 = w ∨ e.2 = w)
  have hd : E.filter (fun e => ¬ (e.1 = w ∨ e.2 = w)) = E.drop w := by
    ext e
    simp [not_or]
  rw [hd, add_comm] at h
  exact h

theorem deg_drop_self (E : Edges V) (w : V) : (E.drop w).deg w = 0 := by
  simp only [deg, card_eq_zero, inc, filter_eq_empty_iff, mem_drop]
  exact fun _ he h => h.elim he.2.1 he.2.2

variable [Fintype V]

@[simp] theorem mem_nbr : u ∈ E.nbr w ↔ E.Adj w u := by simp [nbr]

@[simp] theorem mem_wing : u ∈ E.wing w v ↔ u ≠ v ∧ E.Adj w u := by simp [wing]

theorem card_nbr (he : E.Simple) (w : V) : (E.nbr w).card = E.deg w := by
  let g (v : V) := if (w,v) ∈ E then (w,v) else (v,w)
  have f (e : V × V) (h : e ∈ E.inc w) :
      E.Adj w (other w e) ∧ g (other w e) = e := by
    rcases e with ⟨a,b⟩
    obtain ⟨hab,h'⟩ := mem_filter.mp h
    have hne : a ≠ b := (he _ hab).1
    have hr : (b,a) ∉ E := (he _ hab).2
    change a = w ∨ b = w at h'
    rcases h' with rfl | rfl
    · simp [other, g, Adj, hab]
    · simp [other, g, Adj, hab, hr, hne]
  symm
  refine card_bij (fun e _ => other w e) (fun e h => mem_nbr.mpr (f e h).1) ?_ ?_
  · intro e h e' h' hEq
    exact (f e h).2.symm.trans ((congrArg g hEq).trans (f e' h').2)
  · intro v h
    have hv := (mem_nbr.mp h).ne he
    rcases mem_nbr.mp h with h | h
    · exact ⟨(w,v),mem_filter.mpr ⟨h,Or.inl rfl⟩,by simp [other]⟩
    · exact ⟨(v,w),mem_filter.mpr ⟨h,Or.inr rfl⟩,by simp [other, hv.symm]⟩

theorem deg_of_adj_iff (he : E.Simple) (hf : F.Simple)
    (h : ∀ v, E.Adj u v ↔ F.Adj u v) : E.deg u = F.deg u := by
  have e : E.nbr u = F.nbr u := by ext i; simpa only [mem_nbr] using h i
  rw [← card_nbr he, ← card_nbr hf, e]

theorem deg_drop_ne (he : E.Simple) (h : v ≠ w) :
    (E.drop w).deg v = if E.Adj w v then E.deg v - 1 else E.deg v := by
  have e : (E.drop w).nbr v = (E.nbr v).erase w := by
    ext i
    simp [adj_drop, h, and_comm]
  rw [← card_nbr (he.drop w), e]
  split
  next hv => rw [card_erase_of_mem (mem_nbr.mpr hv.symm), card_nbr he]
  next hv =>
    have hn : w ∉ E.nbr v := fun h' => hv (mem_nbr.mp h').symm
    rw [erase_eq_of_not_mem hn, card_nbr he]

theorem deg_drop_adj (he : E.Simple) (h : E.Adj w v) :
    (E.drop w).deg v = E.deg v - 1 := by
  rw [deg_drop_ne he (h.ne he).symm, if_pos h]

theorem deg_drop_far (he : E.Simple) (hv : v ≠ w) (h : ¬ E.Adj w v) :
    (E.drop w).deg v = E.deg v := by rw [deg_drop_ne he hv, if_neg h]

theorem card_wing (he : E.Simple) (h : E.Adj w v) :
    (E.wing w v).card = E.deg w - 1 := by
  rw [wing, card_erase_of_mem (mem_nbr.mpr h), card_nbr he]

/-- Count a contribution at both ends of every edge. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (he : E.Simple) (f : V → M) :
    ∑ e ∈ E, (f e.1 + f e.2) = ∑ v, E.deg v • f v := by
  have h (e : V × V) (h : e ∈ E) :
      f e.1 + f e.2 = ∑ v, if e.1 = v ∨ e.2 = v then f v else 0 := by
    have hne := (he _ h).1
    rw [← sum_filter]
    have ht : univ.filter (fun v => e.1 = v ∨ e.2 = v) = {e.1,e.2} := by
      ext v
      simp [eq_comm]
    rw [ht, sum_pair hne]
  rw [sum_congr rfl h, sum_comm]
  exact sum_congr rfl fun v _ => by rw [← sum_filter, sum_const]; rfl

theorem prod_ends {M : Type*} [CommMonoid M] (he : E.Simple) (f : V → M) :
    ∏ e ∈ E, (f e.1 * f e.2) = ∏ v, f v ^ E.deg v := by
  have h (e : V × V) (h : e ∈ E) :
      f e.1 * f e.2 = ∏ v, if e.1 = v ∨ e.2 = v then f v else 1 := by
    have hne := (he _ h).1
    rw [← prod_filter]
    have ht : univ.filter (fun v => e.1 = v ∨ e.2 = v) = {e.1,e.2} := by
      ext v
      simp [eq_comm]
    rw [ht, prod_pair hne]
  rw [prod_congr rfl h, prod_comm]
  exact prod_congr rfl fun v _ => by rw [← prod_filter, prod_const]; rfl

theorem handshake (he : E.Simple) : 2 * E.card = ∑ v, E.deg v := by
  have h := sum_ends he (fun _ => (1 : ℕ))
  simpa [mul_comm] using h

theorem prod_inc (he : E.Simple) {M : Type*} [CommMonoid M] (w : V)
    (f : V → M) : ∏ e ∈ E.inc w, f (other w e) = ∏ v ∈ E.nbr w, f v := by
  have hsub : (E.inc w).image (other w) ⊆ E.nbr w := by
    intro v hv
    obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp hv
    obtain ⟨hab,h'⟩ := mem_filter.mp h
    have hne : a ≠ b := (he _ hab).1
    change a = w ∨ b = w at h'
    rcases h' with rfl | rfl
    · simp [other, Adj, hab]
    · simp [other, Adj, hab, hne]
  have hsup : E.nbr w ⊆ (E.inc w).image (other w) := by
    intro v hv
    have hne := (mem_nbr.mp hv).ne he
    rcases mem_nbr.mp hv with h | h
    · exact mem_image.mpr ⟨(w,v),mem_filter.mpr ⟨h,Or.inl rfl⟩,by simp [other]⟩
    · exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨h,Or.inr rfl⟩,by simp [other,hne.symm]⟩
  have him := Subset.antisymm hsub hsup
  have hinj : Set.InjOn (other w) (E.inc w : Set (V × V)) :=
    card_image_iff.mp (by rw [him, card_nbr he]; rfl)
  rw [← him, prod_image hinj]

end Cubic.Edges
