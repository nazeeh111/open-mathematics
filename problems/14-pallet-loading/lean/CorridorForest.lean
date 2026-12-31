import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting targets in two systems of ordered lists

An edge identifier may have the same endpoints as another edge. A switch
consists of two disjoint nonempty matchings with the same projections.
The proof constructs one by following a walk until a shortest return.
No graph library or geometric assumption is needed for the edge bound.
-/

namespace PalletLoading.CorridorForest

open Finset

variable {E R C : Type*} [DecidableEq R] [DecidableEq C]

/-- Two colors of an alternating circuit. Connectivity is unnecessary. -/
structure Switch (r : E → R) (c : E → C) (s p n : Finset E) : Prop where
  pos : p.Nonempty
  neg : n.Nonempty
  subP : p ⊆ s
  subN : n ⊆ s
  sep : Disjoint p n
  rowP : Set.InjOn r ↑p
  rowN : Set.InjOn r ↑n
  colP : Set.InjOn c ↑p
  colN : Set.InjOn c ↑n
  rows : p.image r = n.image r
  cols : p.image c = n.image c

variable {r : E → R} {c : E → C} {s p n : Finset E}

theorem Switch.flip (h : Switch r c s p n) : Switch r c s n p :=
  ⟨h.neg, h.pos, h.subN, h.subP, h.sep.symm, h.rowN, h.rowP, h.colN, h.colP,
    h.rows.symm, h.cols.symm⟩

theorem Switch.transposed (h : Switch r c s p n) : Switch c r s p n :=
  ⟨h.pos, h.neg, h.subP, h.subN, h.sep, h.colP, h.colN, h.rowP, h.rowN,
    h.cols, h.rows⟩

theorem Switch.enlarge {t : Finset E} (h : Switch r c s p n) (sub : s ⊆ t) :
    Switch r c t p n :=
  ⟨h.pos, h.neg, h.subP.trans sub, h.subN.trans sub, h.sep, h.rowP, h.rowN,
    h.colP, h.colN, h.rows, h.cols⟩

/-- Every occupied vertex on this side has at least two distinct edges. -/
def Branches (r : E → R) (s : Finset E) : Prop :=
  ∀ e ∈ s, ∃ f ∈ s, f ≠ e ∧ r f = r e

variable [DecidableEq E]

omit [DecidableEq R] in
private theorem nextEdge (h : Branches r s) :
    ∃ f : E → E, ∀ e ∈ s, f e ∈ s ∧ f e ≠ e ∧ r (f e) = r e := by
  have chooseOne (e : E) : ∃ v, e ∈ s → v ∈ s ∧ v ≠ e ∧ r v = r e := by
    by_cases he : e ∈ s
    · obtain ⟨v, hv, hn, hr⟩ := h e he
      exact ⟨v, fun _ => ⟨hv, hn, hr⟩⟩
    · exact ⟨e, fun he' => (he he').elim⟩
  exact ⟨fun e => (chooseOne e).choose, fun e => (chooseOne e).choose_spec⟩

/-- In a shortest return window the two endpoint sequences are injective. -/
private def Separate {A : Type*} (f : ℕ → A) (m : ℕ) : Prop :=
  ∀ i j, i < j → j < i + m → f i ≠ f j

private theorem sameIndex {A : Type*} {f : ℕ → A} {m k i j : ℕ}
    (h : Separate f m) (hi : i ∈ Ico k (k + m)) (hj : j ∈ Ico k (k + m))
    (e : f i = f j) : i = j := by
  rw [mem_Ico] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j hlt (by omega) e).elim
  · exact heq
  · exact (h j i hgt (by omega) e.symm).elim

omit [DecidableEq R] in
private theorem matchImage {u : ℕ → E} {m k : ℕ}
    (h : Separate (fun i => r (u i)) m) :
    Set.InjOn r ↑((Ico k (k+m)).image u) := by
  intro a ha b hb he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  exact congrArg u (sameIndex h hi hj he)

/-- A segment starts at column c(u k) and returns to it after m pairs.
    The row in each pair is shared, and v i leads to column c(u (i+1)). -/
private theorem closeWindow (r : E → R) (c : E → C) {u v : ℕ → E}
    {k m : ℕ} (hm : 0 < m)
    (hu : ∀ i, u i ∈ s) (hv : ∀ i, v i ∈ s)
    (neq : ∀ i, v i ≠ u i)
    (row : ∀ i, r (v i) = r (u i))
    (col : ∀ i, c (v i) = c (u (i+1)))
    (sepR : Separate (fun i => r (u i)) m)
    (sepC : Separate (fun i => c (u i)) m)
    (close : c (u k) = c (u (k+m))) :
    ∃ p n, Switch r c s p n := by
  let w := Ico k (k+m)
  have hk : k ∈ w := mem_Ico.mpr (by omega)
  have last : k+m-1 ∈ w := mem_Ico.mpr (by omega)
  refine ⟨w.image u, w.image v, ⟨u k, mem_image_of_mem u hk⟩,
    ⟨v k, mem_image_of_mem v hk⟩, ?_, ?_, ?_, matchImage sepR, ?_,
    matchImage sepC, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hu i
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hv i
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    obtain ⟨j, hj, eq⟩ := mem_image.mp he'
    have eq' : j = i := sameIndex sepR hj hi ((row j).symm.trans (congrArg r eq))
    subst j
    exact neq i eq
  · apply matchImage
    intro i j hlt hlt' he
    simp only [row] at he
    exact sepR i j hlt hlt' he
  · apply matchImage
    intro i j hlt hlt' he
    simp only [col] at he
    exact sepC (i+1) (j+1) (by omega) (by omega) he
  · rw [image_image, image_image]
    exact image_congr (fun i _ => (row i).symm)
  · rw [image_image, image_image]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      by_cases h : i = k
      · subst i
        refine mem_image.mpr ⟨k+m-1, last, ?_⟩
        simp only [Function.comp_apply, col, show k+m-1+1 = k+m by omega, close]
      · have hi' := mem_Ico.mp hi
        refine mem_image.mpr ⟨i-1, mem_Ico.mpr (by omega), ?_⟩
        simp only [Function.comp_apply, col, show i-1+1 = i by omega]
    · intro hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hi' := mem_Ico.mp hi
      by_cases h : i+1 = k+m
      · exact mem_image.mpr ⟨k, hk, by simp only [Function.comp_apply, col, h, close]⟩
      · exact mem_image.mpr ⟨i+1, mem_Ico.mpr (by omega), (col i).symm⟩

/-- A finite bipartite multigraph without leaves contains a switch,
    including the possible two-edge switch on parallel edges. -/
theorem switch_of_branches (hs : s.Nonempty) (br : Branches r s) (bc : Branches c s) :
    ∃ p n, Switch r c s p n := by
  classical
  obtain ⟨Rnext, hr⟩ := nextEdge br
  obtain ⟨Cnext, hc⟩ := nextEdge bc
  obtain ⟨start, he⟩ := hs
  let u := fun i : ℕ => Nat.rec (motive := fun _ => E) start (fun _ a => Cnext (Rnext a)) i
  let v := fun i => Rnext (u i)
  have hu (i : ℕ) : u i ∈ s := by
    induction i with
    | zero => exact he
    | succ i ih => exact (hc _ (hr _ ih).1).1
  have hv (i : ℕ) : v i ∈ s := (hr _ (hu i)).1
  have row (i : ℕ) : r (v i) = r (u i) := (hr _ (hu i)).2.2
  have col (i : ℕ) : c (v i) = c (u (i+1)) := (hc _ (hv i)).2.2.symm
  let returns (m : ℕ) := 0 < m ∧ ∃ i, r (u i) = r (u (i+m)) ∨ c (u i) = c (u (i+m))
  have existsReturn : ∃ m, returns m := by
    obtain ⟨i, _, j, _, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (s.card+1)) (t := s) (f := u) (by simp) (fun i _ => hu i)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j-i, by omega, i, Or.inl (by rw [show i+(j-i) = j by omega, heq])⟩
    · exact ⟨i-j, by omega, j, Or.inl (by rw [show j+(i-j) = i by omega, heq])⟩
  let m := Nat.find existsReturn
  obtain ⟨hm, k, hret⟩ : returns m := Nat.find_spec existsReturn
  have noEarly (i j : ℕ) (hlt : i < j) (hshort : j < i+m) :
      ¬ (r (u i) = r (u j) ∨ c (u i) = c (u j)) := by
    intro bad
    have ht : returns (j-i) := ⟨by omega, i, by rw [show i+(j-i) = j by omega]; exact bad⟩
    have : m ≤ j-i := Nat.find_min' existsReturn ht
    omega
  have sr : Separate (fun i => r (u i)) m :=
    fun i j hi hj h => noEarly i j hi hj (.inl h)
  have sc : Separate (fun i => c (u i)) m :=
    fun i j hi hj h => noEarly i j hi hj (.inr h)
  rcases hret with retR | retC
  · have sr' : Separate (fun i => r (v i)) m := by
      intro i j hl hs' he'
      simp only [row] at he'
      exact sr i j hl hs' he'
    have sc' : Separate (fun i => c (v i)) m := by
      intro i j hl hs' he'
      simp only [col] at he'
      exact sc (i+1) (j+1) (by omega) (by omega) he'
    obtain ⟨p, n, h⟩ := closeWindow c r (u := v) (v := fun i => u (i+1)) (k := k)
      hm hv (fun i => hu (i+1)) (fun i => (hc _ (hv i)).2.1)
      (fun i => (col i).symm) (fun i => (row (i+1)).symm) sc' sr' (by rw [row, row, retR])
    exact ⟨p, n, h.transposed⟩
  · exact closeWindow r c hm hu hv (fun i => (hr _ (hu i)).2.1) row col sr sc retC


omit [DecidableEq E] [DecidableEq R] in
private theorem leaf (h : ¬ Branches r s) :
    ∃ e ∈ s, ∀ f ∈ s, f ≠ e → r f ≠ r e := by
  classical
  simp only [Branches, not_forall, not_exists, not_and] at h
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h⟩

private theorem shrink (h : ¬ Branches r s) :
    ∃ e ∈ s, ((s.erase e).image r).card < (s.image r).card := by
  obtain ⟨e, he, only⟩ := leaf h
  refine ⟨e, he, card_lt_card ((ssubset_iff_of_subset (image_mono _ (erase_subset e s))).mpr ?_)⟩
  refine ⟨r e, mem_image_of_mem r he, ?_⟩
  intro he'
  obtain ⟨f, hf, hfe⟩ := mem_image.mp he'
  exact only f (mem_erase.mp hf).2 (mem_erase.mp hf).1 hfe

/-- If there is no alternating switch, every nonempty subgraph has
    a degree-one vertex. This is the leaf characterization of a forest. -/
theorem has_leaf (h : ¬ ∃ p n, Switch r c s p n)
    {t : Finset E} (sub : t ⊆ s) (ht : t.Nonempty) :
    ¬ Branches r t ∨ ¬ Branches c t := by
  by_cases hr : Branches r t
  · right
    intro hc
    obtain ⟨p, n, sw⟩ := switch_of_branches ht hr hc
    exact h ⟨p, n, sw.enlarge sub⟩
  · exact .inl hr

/-- Strict forest bound, counting just the vertices incident to the edges. -/
theorem forest_bound (h : ¬ ∃ p n, Switch r c s p n) (hs : s.Nonempty) :
    s.card + 1 ≤ (s.image r).card + (s.image c).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have step : ∃ e ∈ s, ((s.erase e).image r).card + ((s.erase e).image c).card <
        (s.image r).card + (s.image c).card := by
      rcases has_leaf h (Subset.refl s) hs with hr | hc
      · obtain ⟨e, he, hlt⟩ := shrink hr
        exact ⟨e, he, Nat.add_lt_add_of_lt_of_le hlt (card_le_card (image_mono _ (erase_subset e s)))⟩
      · obtain ⟨e, he, hlt⟩ := shrink hc
        exact ⟨e, he, Nat.add_lt_add_of_le_of_lt (card_le_card (image_mono _ (erase_subset e s))) hlt⟩
    obtain ⟨e, he, hlt⟩ := step
    have count := card_erase_of_mem he
    by_cases ht : (s.erase e).Nonempty
    · have recur := ih (s.erase e) (erase_ssubset he) (by
        rintro ⟨p, n, sw⟩
        exact h ⟨p, n, sw.enlarge (erase_subset e s)⟩) ht
      omega
    · have he0 : (s.erase e).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)
      have nr := card_pos.mpr (hs.image r)
      have nc := card_pos.mpr (hs.image c)
      omega

#print axioms has_leaf
#print axioms switch_of_branches
#print axioms forest_bound


/-! ## Natural weights and the exact transfer condition -/

/-- The part of a finite set at one vertex. -/
def atVertex (r : E → R) (s : Finset E) (z : R) := s.filter (fun e => r e = z)

/-- A feasible local change, expressed using only incidences and weights.
    A weight zero deletes a target. Geometric realizability is external. -/
structure Transfer (r : E → R) (c : E → C) (s : Finset E)
    (blocked : E → Prop) (w w' : E → ℕ) : Prop where
  fixed : ∀ e ∉ s, w' e = w e
  total : ∑ e ∈ s, w' e = ∑ e ∈ s, w e
  rowSum : ∀ y, ∑ e ∈ atVertex r s y, w' e = ∑ e ∈ atVertex r s y, w e
  colSum : ∀ x, ∑ e ∈ atVertex c s x, w' e = ∑ e ∈ atVertex c s x, w e
  rowDrop : Set.InjOn r ↑(s.filter fun e => w' e = 0)
  colDrop : Set.InjOn c ↑(s.filter fun e => w' e = 0)
  safe : ∀ e ∈ s, w' e = 0 → ¬blocked e

/-- Lexicographic descent in support size and the number of heavy weights. -/
structure Improvement (r : E → R) (c : E → C) (s : Finset E)
    (blocked : E → Prop) (w w' : E → ℕ) : Prop extends Transfer r c s blocked w w' where
  smaller : (s.filter fun e => 0 < w' e).card < s.card ∨
    ((s.filter fun e => 0 < w' e).card = s.card ∧
      (s.filter fun e => 1 < w' e).card < (s.filter fun e => 1 < w e).card)

private def amount (p : Finset E) (d : ℕ) (e : E) := if e ∈ p then d else 0

private theorem singleAmount (sub : p ⊆ s) (inj : Set.InjOn r ↑p) (z : R) (d : ℕ) :
    ∑ e ∈ atVertex r s z, amount p d e = if z ∈ p.image r then d else 0 := by
  by_cases mem : z ∈ p.image r
  · rw [if_pos mem]
    obtain ⟨a, ha, rfl⟩ := mem_image.mp mem
    rw [sum_eq_single_of_mem a (show a ∈ atVertex r s (r a) from mem_filter.mpr ⟨sub ha, rfl⟩)]
    · exact if_pos ha
    · intro b hb hba
      exact if_neg (fun hp => hba (inj hp ha (mem_filter.mp hb).2))
  · rw [if_neg mem]
    exact sum_eq_zero (fun b hb => if_neg (fun hp =>
      mem (mem_image.mpr ⟨b, hp, (mem_filter.mp hb).2⟩)))

private theorem allAmount (sub : p ⊆ s) (d : ℕ) :
    ∑ e ∈ s, amount p d e = p.card • d := by
  unfold amount
  rw [← sum_filter]
  have eq : s.filter (fun e => e ∈ p) = p := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [eq, sum_const]

omit [DecidableEq E] in
private theorem cancelSums {w w' a b : E → ℕ} (t : Finset E)
    (change : ∀ e, w' e + a e = w e + b e)
    (bal : ∑ e ∈ t, a e = ∑ e ∈ t, b e) :
    ∑ e ∈ t, w' e = ∑ e ∈ t, w e := by
  have h := sum_congr (s₁ := t) (s₂ := t) (f := fun e => w' e + a e)
    (g := fun e => w e + b e) rfl (fun e _ => change e)
  rw [sum_add_distrib, sum_add_distrib, bal] at h
  exact Nat.add_right_cancel h

private theorem eachVertex {w w' : E → ℕ} {d : ℕ}
    (change : ∀ e, w' e + amount p d e = w e + amount n d e)
    (sp : p ⊆ s) (sn : n ⊆ s)
    (ip : Set.InjOn r ↑p) (ineg : Set.InjOn r ↑n) (proj : p.image r = n.image r)
    (z : R) : ∑ e ∈ atVertex r s z, w' e = ∑ e ∈ atVertex r s z, w e := by
  apply cancelSums _ change
  rw [singleAmount sp ip, singleAmount sn ineg, proj]

variable {blocked : E → Prop} {w : E → ℕ}

private theorem improveAt (sw : Switch r c s p n)
    (pos : ∀ a ∈ s, 0 < w a)
    (legal : ∀ a ∈ s, w a = 1 → ¬blocked a)
    (a : E) (ha : a ∈ p) (leastP : ∀ b ∈ p, w a ≤ w b) (leastN : ∀ b ∈ n, w a ≤ w b) :
    ∃ w', Improvement r c s blocked w w' := by
  let d := if w a = 1 then 1 else w a - 1
  let w' (e : E) := if e ∈ p then w e - d else w e + amount n d e
  have positive := pos a (sw.subP ha)
  have cap : d ≤ w a := by unfold d; split <;> omega
  have change (e : E) : w' e + amount p d e = w e + amount n d e := by
    by_cases he : e ∈ p
    · have hne := disjoint_left.mp sw.sep he
      have le := leastP e he
      simp only [w', amount, if_pos he, if_neg hne]
      omega
    · simp only [w', amount, if_neg he, Nat.add_zero]
  have unchanged (e : E) (hp : e ∉ p) (hn : e ∉ n) : w' e = w e := by
    simp only [w', amount, if_neg hp, if_neg hn, Nat.add_zero]
  have gone (e : E) (he : e ∈ s) (zero : w' e = 0) : e ∈ p ∧ w e = 1 := by
    have ep := pos e he
    by_cases hp : e ∈ p
    · refine ⟨hp, ?_⟩
      have le := leastP e hp
      simp only [w', if_pos hp] at zero
      unfold d at zero
      split at zero <;> omega
    · simp only [w', if_neg hp] at zero
      omega
  have inside : ∀ e ∈ s.filter (fun e => w' e = 0), e ∈ p := by
    intro e he
    obtain ⟨hs, hz⟩ := mem_filter.mp he
    exact (gone e hs hz).1
  refine ⟨w', ⟨fun e he => unchanged e (fun hp => he (sw.subP hp)) (fun hn => he (sw.subN hn)),
    cancelSums s change ?_, eachVertex change sw.subP sw.subN sw.rowP sw.rowN sw.rows,
    eachVertex change sw.subP sw.subN sw.colP sw.colN sw.cols,
    fun e he f hf => sw.rowP (inside e he) (inside f hf),
    fun e he f hf => sw.colP (inside e he) (inside f hf),
    fun e he hz => legal e he (gone e he hz).2⟩, ?_⟩
  · have equal : p.card = n.card := by
      rw [← card_image_of_injOn sw.rowP, ← card_image_of_injOn sw.rowN, sw.rows]
    rw [allAmount sw.subP, allAmount sw.subN, equal]
  · by_cases one : w a = 1
    · left
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset _ s)).mpr ⟨a, sw.subP ha, ?_⟩
      simp [w', d, ha, one]
    · right
      have large : 1 < w a := by omega
      have wa : w' a = 1 := by
        simp only [w', d, if_pos ha, if_neg one]
        omega
      constructor
      · have equal : s.filter (fun e => 0 < w' e) = s := by
          ext e
          rw [mem_filter]
          refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
          by_contra bad
          obtain ⟨hp, unit⟩ := gone e he (by omega)
          have le := leastP e hp
          omega
        rw [equal]
      · apply card_lt_card
        have sub : s.filter (fun e => 1 < w' e) ⊆ s.filter (fun e => 1 < w e) := by
          intro e he
          obtain ⟨hs, big⟩ := mem_filter.mp he
          refine mem_filter.mpr ⟨hs, ?_⟩
          by_cases hp : e ∈ p
          · exact lt_of_lt_of_le large (leastP e hp)
          by_cases hn : e ∈ n
          · exact lt_of_lt_of_le large (leastN e hn)
          rw [unchanged e hp hn] at big
          exact big
        exact (ssubset_iff_of_subset sub).mpr ⟨a, mem_filter.mpr ⟨sw.subP ha, large⟩,
          fun he => by have := (mem_filter.mp he).2; omega⟩

/-- Each switch yields a local transfer preserving every list total.
    Orient it toward a globally lightest edge, subtract one if that edge
    is a unit and otherwise subtract its weight minus one. -/
theorem improve_of_switch (sw : Switch r c s p n)
    (pos : ∀ a ∈ s, 0 < w a) (legal : ∀ a ∈ s, w a = 1 → ¬blocked a) :
    ∃ w', Improvement r c s blocked w w' := by
  obtain ⟨a, ha, least⟩ := exists_min_image (p ∪ n) w (sw.pos.mono subset_union_left)
  have lp (b : E) (hb : b ∈ p) := least b (mem_union_left n hb)
  have ln (b : E) (hb : b ∈ n) := least b (mem_union_right p hb)
  rcases mem_union.mp ha with h | h
  · exact improveAt sw pos legal a h lp ln
  · exact improveAt sw.flip pos legal a h ln lp

/-- The unprotected targets other than blocked unit targets have at most
    one fewer edge than their number of occupied row and column lists,
    whenever no local transfer of the specified kind improves the weights. -/
theorem terminal_bound (hs : s.Nonempty) (pos : ∀ a ∈ s, 0 < w a)
    (legal : ∀ a ∈ s, w a = 1 → ¬blocked a)
    (terminal : ¬ ∃ w', Improvement r c s blocked w w') :
    s.card + 1 ≤ (s.image r).card + (s.image c).card := by
  apply forest_bound _ hs
  rintro ⟨p, n, sw⟩
  exact terminal (improve_of_switch sw pos legal)

#print axioms improve_of_switch
#print axioms terminal_bound


/-! ## From admissibility to terminality -/

/-- The set of weights strictly above a threshold, counted on the full
    finite universe of identifiers, including the fixed targets. -/
def above (b : ℕ) (s : Finset E) (w : E → ℕ) := s.filter (fun e => b < w e)

private theorem count_split {t : Finset E} (sub : s ⊆ t)
    {w' : E → ℕ} (fixed : ∀ e ∉ s, w' e = w e) (b : ℕ) :
    (above b t w').card + (above b s w).card =
      (above b t w).card + (above b s w').card := by
  have eq (f : E → ℕ) : above b t f = above b s f ∪ above b (t \ s) f := by
    ext e
    simp only [above, mem_filter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨ht, h⟩
      by_cases hs : e ∈ s
      · exact .inl ⟨hs, h⟩
      · exact .inr ⟨⟨ht, hs⟩, h⟩
    · rintro (⟨hs, h⟩ | ⟨⟨ht, _⟩, h⟩)
      · exact ⟨sub hs, h⟩
      · exact ⟨ht, h⟩
  have count (f : E → ℕ) : (above b t f).card =
      (above b s f).card + (above b (t \ s) f).card := by
    rw [eq, card_union_of_disjoint]
    rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.mp (mem_filter.mp he').1).2 (mem_filter.mp he).1
  have rest : above b (t \ s) w' = above b (t \ s) w := by
    apply filter_congr
    intro e he
    rw [fixed e (mem_sdiff.mp he).2]
  rw [count w', count w, rest]
  omega

/-- The geometric input is isolated in 'realize'. Every allowed transfer
    must be attainable with the new weights. The two minimum hypotheses
    are the successive objectives on all targets. -/
theorem minimal_terminal {t : Finset E} (sub : s ⊆ t)
    (pos : ∀ e ∈ s, 0 < w e) (admissible : (E → ℕ) → Prop)
    (realize : ∀ w', Transfer r c s blocked w w' → admissible w')
    (few : ∀ w', admissible w' → (above 0 t w).card ≤ (above 0 t w').card)
    (light : ∀ w', admissible w' → (above 0 t w').card = (above 0 t w).card →
      (above 1 t w).card ≤ (above 1 t w').card) :
    ¬ ∃ w', Improvement r c s blocked w w' := by
  rintro ⟨w', better⟩
  have good := realize w' better.toTransfer
  have count0 := count_split sub better.fixed 0
  have count1 := count_split sub better.fixed 1
  have full : above 0 s w = s := by
    ext e
    rw [above, mem_filter]
    exact ⟨And.left, fun h => ⟨h, pos e h⟩⟩
  rw [full] at count0
  have bound := few w' good
  have better' : (above 0 s w').card < s.card ∨
      ((above 0 s w').card = s.card ∧ (above 1 s w').card < (above 1 s w).card) :=
    better.smaller
  rcases better' with fewer | ⟨same, heavy⟩
  · omega
  · have bound1 := light w' good (by omega)
    omega

#print axioms minimal_terminal

/-! ## Orders inside runs -/

/-- True denotes increasing, false decreasing. -/
def Goes (d : Bool) (x y : ℕ) : Prop := if d then x < y else y < x

private theorem direction_unique {a b : Bool} {x y : ℕ}
    (h : Goes a x y) (g : Goes b x y) : a = b := by
  cases a <;> cases b <;> simp [Goes] at * <;> omega

private theorem direction_trans {a : Bool} {x y z : ℕ}
    (h : Goes a x y) (g : Goes a y z) : Goes a x z := by
  cases a <;> simp [Goes] at * <;> omega

/-- Consecutive survivors in a common run follow the directions prescribed
    by both local triples. The slot coordinate is the primary ordering key. -/
def LocalOrder (s : Finset E) (run : E → R) (slot cross : E → ℕ)
    (dir : E → Bool) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, run a = run b → slot a < slot b →
    (¬ ∃ e ∈ s, run a = run e ∧ slot a < slot e ∧ slot e < slot b) →
    Goes (dir a) (cross a) (cross b) ∧ Goes (dir b) (cross a) (cross b)

omit [DecidableEq R] [DecidableEq E] in
theorem run_order {slot cross : E → ℕ} {dir : E → Bool}
    (h : LocalOrder s r slot cross dir)
    {a b : E} (ha : a ∈ s) (hb : b ∈ s) (he : r a = r b) (hlt : slot a < slot b) :
    dir a = dir b ∧ Goes (dir a) (cross a) (cross b) := by
  generalize gap : slot b - slot a = m
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    by_cases mid : ∃ e ∈ s, r a = r e ∧ slot a < slot e ∧ slot e < slot b
    · obtain ⟨e, hs, hr, left, right⟩ := mid
      obtain ⟨d1, h1⟩ := ih (slot e - slot a) (by omega) ha hs hr left rfl
      obtain ⟨d2, h2⟩ := ih (slot b - slot e) (by omega) hs hb (hr.symm.trans he) right rfl
      rw [← d1] at h2
      exact ⟨d1.trans d2, direction_trans h1 h2⟩
    · obtain ⟨h1, h2⟩ := h a ha b hb he hlt mid
      exact ⟨direction_unique h1 h2, h1⟩

omit [DecidableEq R] [DecidableEq C] [DecidableEq E] in
private theorem inversion {x y : E → ℕ} {dr dc : E → Bool}
    (row : LocalOrder s r y x dr) (col : LocalOrder s c x y dc)
    (opp : ∀ e ∈ s, dr e ≠ dc e) {a b : E} (ha : a ∈ s) (hb : b ∈ s)
    (hr : r a = r b) (hc : c a = c b) (lt : y a < y b) : False := by
  obtain ⟨dir, hx⟩ := run_order row ha hb hr lt
  cases eq : dr a with
  | false =>
    have ex := opp b hb
    have d : dc b = true := by
      rw [← dir, eq] at ex
      cases d : dc b <;> simp [d] at ex ⊢
    have lt' : x b < x a := by simpa [Goes, eq] using hx
    have hy := (run_order col hb ha hc.symm lt').2
    simp only [Goes, d, if_true] at hy
    omega
  | true =>
    have ex := opp a ha
    have d : dc a = false := by
      rw [eq] at ex
      cases d : dc a <;> simp [d] at ex ⊢
    have lt' : x a < x b := by simpa [Goes, eq] using hx
    have hy := (run_order col ha hb hc lt').2
    simp [Goes, d] at hy
    omega

omit [DecidableEq E] in
/-- With opposite local directions a pair of runs contains at most one
    common target. Hence the surviving blocked units obey a product bound. -/
theorem run_bound {x y : E → ℕ} {dr dc : E → Bool}
    (row : LocalOrder s r y x dr) (col : LocalOrder s c x y dc)
    (opp : ∀ e ∈ s, dr e ≠ dc e)
    (slots : ∀ a ∈ s, ∀ b ∈ s, r a = r b → y a = y b → a = b) :
    s.card ≤ (s.image r).card * (s.image c).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun e => (r e, c e)) ?_ ?_
  · intro e he
    exact mem_product.mpr ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩
  · intro a ha b hb eq
    have hr : r a = r b := congrArg Prod.fst eq
    have hc : c a = c b := congrArg Prod.snd eq
    rcases lt_trichotomy (y a) (y b) with hlt | he | hgt
    · exact (inversion row col opp ha hb hr hc hlt).elim
    · exact slots a ha b hb hr he
    · exact (inversion row col opp hb ha hr.symm hc.symm hgt).elim

#print axioms run_order
#print axioms run_bound


/-! ## Counting the runs and assembling the quadratic estimate -/

/-- A run is named by its list head, by the preceding occurrence of a
    protected target, or by the preceding edge of the exceptional graph. -/
abbrev RunName (R E : Type*) := R ⊕ ((R × E) ⊕ E)

/-- An incidence at an end is specified by the list and the target.
    At most one non-end occurrence in this direction is used per protected
    target. A protected target may occur at several ends. -/
structure Side (r : E → R) (edges kept units : Finset E) (k : ℕ) where
  lists : Finset R
  ends : Finset (R × E)
  inner : Finset (R × E)
  name : E → RunName R E
  listBound : lists.card ≤ k
  endBound : ends.card ≤ 2 * lists.card
  incident : ∀ e ∈ edges, r e ∈ lists
  protectedInner : ∀ a ∈ inner, a.2 ∈ kept
  oneInner : Set.InjOn (fun a : R × E => a.2) ↑inner
  named : ∀ e ∈ units, name e ∈ lists.disjSum ((ends ∪ inner).disjSum edges)

variable {kept units t : Finset E} {k : ℕ}

theorem Side.run_count (side : Side r s kept units k)
    (hk : kept.card ≤ 4*k) (hs : s.card ≤ 2*k) :
    (units.image side.name).card ≤ 9*k := by
  have sub : units.image side.name ⊆
      side.lists.disjSum ((side.ends ∪ side.inner).disjSum s) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact side.named e he
  have h := card_le_card sub
  rw [card_disjSum, card_disjSum] at h
  have ne := side.endBound
  have nl := side.listBound
  have u := card_union_le side.ends side.inner
  have ni := card_le_card_of_injOn (fun a : R × E => a.2) side.protectedInner side.oneInner
  omega

/-- The geometric data needed at one layout. The names of runs may be
    chosen by cutting each ordered list at every protected or exceptional
    entry. Nothing here presupposes the number of exceptional edges or
    surviving units, or a bound on how many targets two runs share. -/
structure Layout (R C : Type*) [DecidableEq R] [DecidableEq C]
    (t : Finset E) (k : ℕ) (admissible : (E → ℕ) → Prop) (w : E → ℕ) where
  edges : Finset E
  kept : Finset E
  units : Finset E
  r : E → R
  c : E → C
  x : E → ℕ
  y : E → ℕ
  dr : E → Bool
  dc : E → Bool
  blocked : E → Prop
  cover : above 0 t w ⊆ (edges ∪ kept) ∪ units
  sub : edges ⊆ t
  pos : ∀ e ∈ edges, 0 < w e
  legal : ∀ e ∈ edges, w e = 1 → ¬blocked e
  realize : ∀ w', Transfer r c edges blocked w w' → admissible w'
  row : Side r edges kept units k
  col : Side c edges kept units k
  saved : kept ⊆ row.ends.image Prod.snd ∪ col.ends.image Prod.snd
  localRow : LocalOrder units row.name y x dr
  localCol : LocalOrder units col.name x y dc
  opposite : ∀ e ∈ units, dr e ≠ dc e
  distinct : ∀ a ∈ units, ∀ b ∈ units, row.name a = row.name b → y a = y b → a = b

/-- The two objectives are minimized on the full set of target identifiers. -/
def Minimum (t : Finset E) (admissible : (E → ℕ) → Prop) (w : E → ℕ) : Prop :=
  (∀ w', admissible w' → (above 0 t w).card ≤ (above 0 t w').card) ∧
  (∀ w', admissible w' → (above 0 t w').card = (above 0 t w).card →
    (above 1 t w).card ≤ (above 1 t w').card)

variable {admissible : (E → ℕ) → Prop}

omit [DecidableEq E] in
theorem minimum_exists (t : Finset E) (start : ∃ w, admissible w) :
    ∃ w, admissible w ∧ Minimum t admissible w := by
  classical
  obtain ⟨w₀, good₀⟩ := start
  have first : ∃ m, ∃ w, admissible w ∧ (above 0 t w).card = m :=
    ⟨_, w₀, good₀, rfl⟩
  obtain ⟨w₁, good₁, h₁⟩ := Nat.find_spec first
  have second : ∃ n, ∃ w, admissible w ∧ (above 0 t w).card = Nat.find first ∧
      (above 1 t w).card = n := ⟨_, w₁, good₁, h₁, rfl⟩
  obtain ⟨w, good, h, h'⟩ := Nat.find_spec second
  refine ⟨w, good, ?_, ?_⟩
  · intro u hu
    rw [h]
    exact Nat.find_min' first ⟨u, hu, rfl⟩
  · intro u hu same
    rw [h']
    exact Nat.find_min' second ⟨u, hu, same.trans h, rfl⟩

/-- At a minimum the exception count is at most twice the list budget,
    and the number of occupied identifiers is at most 6k + (9k)^2. -/
theorem quadratic_bound (a : Layout R C t k admissible w) (least : Minimum t admissible w) :
    a.edges.card ≤ 2*k ∧ (above 0 t w).card ≤ 6*k + (9*k) * (9*k) := by
  have fewR := a.row.listBound
  have fewC := a.col.listBound
  have exceptional : a.edges.card ≤ 2*k := by
    by_cases hs : a.edges.Nonempty
    · have term := minimal_terminal a.sub a.pos admissible a.realize least.1 least.2
      have bound := terminal_bound hs a.pos a.legal term
      have rs : a.edges.image a.r ⊆ a.row.lists := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := mem_image.mp hv
        exact a.row.incident e he
      have cs : a.edges.image a.c ⊆ a.col.lists := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := mem_image.mp hv
        exact a.col.incident e he
      have hR := card_le_card rs
      have hC := card_le_card cs
      omega
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
      exact Nat.zero_le _
  refine ⟨exceptional, ?_⟩
  have saved : a.kept.card ≤ 4*k := by
    have h := (card_le_card a.saved).trans (card_union_le _ _)
    have tr : (a.row.ends.image Prod.snd).card ≤ a.row.ends.card := card_image_le
    have tc : (a.col.ends.image Prod.snd).card ≤ a.col.ends.card := card_image_le
    have er := a.row.endBound
    have ec := a.col.endBound
    omega
  have count := run_bound a.localRow a.localCol a.opposite a.distinct
  have u := count.trans (Nat.mul_le_mul (a.row.run_count saved exceptional)
    (a.col.run_count saved exceptional))
  have union₁ := card_union_le a.edges a.kept
  have union₂ := (card_le_card a.cover).trans (card_union_le _ _)
  omega

/-- Conditional shortening with at most 3F+1 lists in each direction.
    The premise supplies geometry, never a bound on the number of targets. -/
theorem exists_short (R C : Type*) [DecidableEq R] [DecidableEq C]
    (t : Finset E) (F : ℕ) (start : ∃ w, admissible w)
    (geometry : ∀ w, admissible w → Nonempty (Layout R C t (3*F+1) admissible w)) :
    ∃ w, admissible w ∧ (above 0 t w).card ≤
      6*(3*F+1) + (9*(3*F+1)) * (9*(3*F+1)) := by
  obtain ⟨w, good, least⟩ := minimum_exists t start
  obtain ⟨a⟩ := geometry w good
  exact ⟨w, good, (quadratic_bound a least).2⟩

#print axioms Side.run_count
#print axioms minimum_exists
#print axioms quadratic_bound
#print axioms exists_short

/-! ## Two parallel edges test both branches of the transfer -/

private theorem parallel : Switch (fun _ : Bool => ()) (fun _ => ())
    {false, true} {false} {true} := by
  constructor <;> simp [Set.InjOn]

example : ∃ w', Improvement (fun _ : Bool => ()) (fun _ => ())
    {false, true} (fun _ => False) (fun _ => 1) w' := by
  exact improve_of_switch parallel (by simp) (by simp)

example : ∃ w', Improvement (fun _ : Bool => ()) (fun _ => ())
    {false, true} (fun _ => True) (fun _ => 2) w' := by
  exact improve_of_switch parallel (by simp) (by simp)

end PalletLoading.CorridorForest

