import CellCached
import CellUnique

/-!
When every cell outside the prescribed rectangles is tiled, the
decoded multiplicities are flags. They identify one actual rectangle
in every admissible completion. A prescribed vacancy mask would allow
a repeated slot, so this statement uses the ordinary window predicate.
-/
namespace PalletLoading.Cells.Section

variable {a b W H m n i j : ℕ} {F G : Frame} {t : Bool} {s : List Origin}

def entry (m n i j : ℕ) (p : Origin) : Prop :=
  p.1 % m = i ∧ p.2 % n = j

theorem starts_missing (none : ∀ p ∈ s, ¬entry m n i j p) :
    starts m n s i j = 0 := by
  induction s with
  | nil => rfl
  | cons p r ih =>
    have miss : ¬entry m n i j p := none _ List.mem_cons_self
    have tail := ih (fun q hq => none q (List.mem_cons_of_mem _ hq))
    by_cases first : p.1 % m = i
    · have last : p.2 % n ≠ j := fun e => miss ⟨first,e⟩
      simp [starts,projected,tail,last]
    · simp [starts,projected,tail,first]

theorem starts_single (different : uniqueSlots m n s) {p : Origin}
    (hp : p ∈ s) (e : entry m n i j p) : starts m n s i j = 1 := by
  induction s with
  | nil => simp at hp
  | cons q r ih =>
    obtain ⟨diff,tail⟩ := List.pairwise_cons.mp different
    rcases List.mem_cons.mp hp with eq|mem
    · subst q
      have none (u : Origin) (hu : u ∈ r) (h : entry m n i j u) : False :=
        diff u hu ⟨h.1.trans e.1.symm,h.2.trans e.2.symm⟩
      simp only [starts,starts_missing none,projected,e.1,e.2,if_true,one_mul,add_zero]
    · have miss : ¬ entry m n i j q := fun h =>
        diff p mem ⟨e.1.trans h.1.symm,e.2.trans h.2.symm⟩
      simp only [starts,ih tail mem]
      by_cases first : q.1 % m = i
      · have last : q.2 % n ≠ j := fun k => miss ⟨first,k⟩
        simp [projected,last]
      · simp [projected,first]

theorem slot_exists (a b i j : ℕ) (t : Bool) (F : Frame) :
    (∃ p ∈ origins t F.inside, entry (other a b t) (width a b t) i j p) ↔
      ∃ u ∈ F.inside, slotKey a b u = (t,i,j) := by
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu,hk⟩ := List.mem_filter.mp mem
    refine ⟨u,hu,?_⟩
    rw [slotKey,beq_iff_eq.mp hk]
    exact Prod.ext rfl (Prod.ext e.1 e.2)
  · rintro ⟨u,hu,eq⟩
    obtain ⟨hk,he⟩ := Prod.mk.inj eq
    have mem : (u.originX,u.originY) ∈ origins t F.inside :=
      List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,beq_iff_eq.mpr hk⟩,rfl⟩
    rw [hk] at he
    exact ⟨_,mem,Prod.mk.inj he⟩

theorem Tiling.slot_cases (h : Tiling a b W H F) (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b) (t : Bool) (i j : ℕ) :
    (slotTable a b t F i j = 0 ∧ ∀ u ∈ F.inside, slotKey a b u ≠ (t,i,j)) ∨
    (slotTable a b t F i j = 1 ∧ ∃! u, u ∈ F.inside ∧ slotKey a b u = (t,i,j)) := by
  have diff := no_repeated_slot pa pb cop sw sh h
  by_cases existsKey : ∃ u ∈ F.inside, slotKey a b u = (t,i,j)
  · obtain ⟨p,hp,ep⟩ := (slot_exists a b i j t F).mpr existsKey
    obtain ⟨u,hu,eu⟩ := existsKey
    exact .inr ⟨starts_single (origins_unique diff t) hp ep, u, ⟨hu,eu⟩,
      fun _ h' => single_value diff h'.1 hu (h'.2.trans eu.symm)⟩
  · have miss := (slot_exists a b i j t F).not.mpr existsKey
    exact .inl ⟨starts_missing (fun p hp e => miss ⟨p,hp,e⟩),
      fun u hu e => existsKey ⟨u,hu,e⟩⟩

theorem Tiling.decoded_slot (h : Tiling a b W H F) (pa : 0 < a) (pb : 0 < b)
    (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (chosen : SidesFit a b W H G) (same : SameBoundary F G)
    (hi : i < other a b t) (hj : j < width a b t) :
    let count := reconstructed a b W H (fun _ _ => 0) G t i j
    (count = 0 ∧ ∀ u ∈ F.inside, slotKey a b u ≠ (t,i,j)) ∨
    (count = 1 ∧ ∃! u, u ∈ F.inside ∧ slotKey a b u = (t,i,j)) := by
  dsimp only
  rw [h.completion.reconstructed_slots pa pb cop sw sh chosen same t i hi j hj]
  exact h.slot_cases pa pb cop sw sh t i j

/-- For every physical rectangle in one order there is exactly one
corresponding rectangle in any completion of another order. -/
theorem Tiling.pair_slot (h : Tiling a b W H F) (g : Tiling a b W H G)
    (pa : 0 < a) (pb : 0 < b) (cop : a.Coprime b) (sw : W < a*b) (sh : H < a*b)
    (same : SameBoundary F G) {u : Inner} (hu : u ∈ F.inside) :
    ∃! v, v ∈ G.inside ∧ slotKey a b v = slotKey a b u := by
  let k := u.kind
  let i := u.originX % other a b k
  let j := u.originY % width a b k
  have pm : 0 < other a b k := by cases k; exact pa; exact pb
  have eq := h.same_slots g pa pb cop sw sh same k i (Nat.mod_lt _ pm)
    j (Nat.mod_lt _ (width_pos pa pb k))
  have one : slotTable a b k F i j = 1 := by
    rcases h.slot_cases pa pb cop sw sh k i j with missing|whole
    · exact False.elim (missing.2 u hu rfl)
    · exact whole.1
  rcases g.slot_cases pa pb cop sw sh k i j with missing|pair
  · have zero := missing.1
    omega
  · exact pair.2

end PalletLoading.Cells.Section
