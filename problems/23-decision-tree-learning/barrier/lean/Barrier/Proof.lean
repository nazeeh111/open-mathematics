import Barrier.Cube

open Finset
open scoped BigOperators

namespace UniformBarrier

variable {I : Type} [DecidableEq I] [Fintype I]

/- Row tables. Each request reserves a different word of a fixed face. -/

theorem reservation_budget (b : ℕ) :
    (8*b).choose b * (2^b * 2^b) ≤ 2^(7*b) := by
  have hs := single_le_sum (s := range (8*b+1))
    (f := fun i => (1:ℕ)^i * 7^(8*b-i) * ((8*b).choose i : ℕ)) (fun _ _ => Nat.zero_le _)
    (a := b) (mem_range.mpr (by omega))
  have hh := add_pow (1:ℕ) 7 (8*b)
  simp only [Nat.cast_id, one_pow, one_mul, show 8*b-b = 7*b by omega] at hh hs
  rw [← hh] at hs
  have hnum := Nat.pow_le_pow_left (show 8^8*(2*2) ≤ 7^7*2^7 by decide) b
  simp only [mul_pow, ← pow_mul] at hnum
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 7) (n := 7*b))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hs).trans hnum

/-- A greedy system of distinct representatives, with room for all requests. -/
theorem reserve {R X : Type} [Nonempty X] (req : Finset R) (fits : R → Finset X)
    (room : ∀ r ∈ req, req.card ≤ (fits r).card) :
    ∃ f : R → X, (∀ r ∈ req, f r ∈ fits r) ∧ Set.InjOn f ↑req := by
  classical
  induction req using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary X, by simp, by simp⟩
  | @insert i r hi ih =>
  obtain ⟨f,hf,hin⟩ := ih (fun u hu =>
    (card_le_card (subset_insert i r)).trans (room u (mem_insert_of_mem hu)))
  have hm : ¬fits i ⊆ r.image f := by
    intro h
    have h1 := (room i (mem_insert_self i r)).trans ((card_le_card h).trans card_image_le)
    simp [card_insert_of_not_mem hi] at h1
  obtain ⟨x,hx,hout⟩ := not_subset.mp hm
  refine ⟨(fun j => if j = i then x else f j), ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · simpa [hji] using hx
    · simpa [hji] using hf j ((mem_insert.mp hj).resolve_left hji)
  intro u hu v hv he
  by_cases hui : u = i
  · by_cases hvi : v = i
    · exact hui.trans hvi.symm
    · exact (hout (mem_image.mpr ⟨v, (mem_insert.mp hv).resolve_left hvi, by simpa [hui,hvi] using he.symm⟩)).elim
  by_cases hvi : v = i
  · exact (hout (mem_image.mpr ⟨u, (mem_insert.mp hu).resolve_left hui, by simpa [hui,hvi] using he⟩)).elim
  exact hin ((mem_insert.mp hu).resolve_left hui) ((mem_insert.mp hv).resolve_left hvi)
    (by simpa [hui,hvi] using he)

abbrev Block (b : ℕ) := Fin (8*b)
abbrev Color (b : ℕ) := Fin (2^b)
abbrev Request (b : ℕ) := Σ S : Finset (Block b), (S → Bool) × Color b

def requests (b : ℕ) : Finset (Request b) :=
  (powersetCard b univ).sigma (fun _ => univ)

def choices {b : ℕ} (r : Request b) : Finset (Input (Block b)) :=
  univ.filter fun x => ∀ i : r.1, x i = r.2.1 i

theorem requests_card (b : ℕ) : (requests b).card ≤ 2^(7*b) := by
  rw [requests, Finset.card_sigma]
  have hs : ∀ S ∈ powersetCard b (univ : Finset (Block b)),
      (univ : Finset ((S → Bool) × Color b)).card = 2^b * 2^b := by
    intro S hS
    simp [Color, Fintype.card_fun, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
  simpa [Block] using reservation_budget b

theorem choices_card {b : ℕ} (r : Request b) (hr : r ∈ requests b) :
    2^(7*b) ≤ (choices r).card := by
  have hh : r.1.card = b := (mem_powersetCard.mp (mem_sigma.mp hr).1).2
  let a := overwrite r.1 (fun _ => false) r.2.1
  have h := refill_bound univ (choices r) r.1 a (by
    intro x _
    simp [choices, a, overwrite]
    exact fun i hi => dif_pos hi)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := b))
  rw [← pow_add, show 7*b+b = 8*b by omega]
  simpa [Input, Block, hh, Fintype.card_fun] using h

/-- A row table simultaneously attaining every color after every b pins. -/
theorem row_table (b : ℕ) :
    ∃ χ : Input (Block b) → Color b, ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ c : Color b, ∃ y, Agrees S y x ∧ χ y = c := by
  classical
  obtain ⟨g,hg,hin⟩ := reserve (requests b) choices
    (fun r hr => (requests_card b).trans (choices_card r hr))
  let χ : Input (Block b) → Color b := fun x =>
    if h : ∃ r ∈ requests b, g r = x then h.choose.2.2 else ⟨0, Nat.pow_pos (by decide)⟩
  refine ⟨χ, ?_⟩
  intro S hS x c
  obtain ⟨U,hsub,_,hU⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (by simp [Block]; omega)
  let r : Request b := ⟨U, (fun i => x i), c⟩
  have hr : r ∈ requests b := mem_sigma.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ U, hU⟩, mem_univ _⟩
  refine ⟨g r, ?_, ?_⟩
  · intro i hi
    exact (mem_filter.mp (hg r hr)).2 ⟨i, hsub hi⟩
  have h : ∃ t ∈ requests b, g t = g r := ⟨r, hr, rfl⟩
  have eq := hin h.choose_spec.1 hr h.choose_spec.2
  simp only [χ, dif_pos h]
  exact congrArg (fun t : Request b => t.2.2) eq

/- Counting the rows and auxiliary bits touched by a partial assignment. -/
theorem total_degree {U V : Type} (left : Finset U) (right : Finset V)
    (R : U → V → Prop) [DecidableRel R] (d : ℕ)
    (cap : ∀ v ∈ right, (left.filter fun u => R u v).card ≤ d) :
    ∑ u ∈ left, (right.filter fun v => R u v).card ≤ right.card * d := by
  simp only [Finset.card_filter] at cap ⊢
  rw [Finset.sum_comm]
  simpa using sum_le_card_nsmul right (fun v => ∑ u ∈ left, if R u v then (1:ℕ) else 0) d cap

theorem many_neighbors {U V : Type} (left : Finset U) (right : Finset V)
    (R : U → V → Prop) [DecidableRel R] (d b : ℕ)
    (cap : ∀ v ∈ right, (left.filter fun u => R u v).card ≤ d) :
    (left.filter fun u => b ≤ (right.filter fun v => R u v).card).card * b ≤
      right.card * d := by
  let big := left.filter fun u => b ≤ (right.filter fun v => R u v).card
  have h1 := total_degree big right R d (fun v hv =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap v hv))
  apply le_trans _ h1
  have h2 := sum_le_sum (s := big)
    (f := fun _ => b) (g := fun u => (right.filter fun v => R u v).card)
    (fun _ hu => (mem_filter.mp hu).2)
  simpa [big] using h2

theorem few_pins {J R : Type} [Fintype J] [DecidableEq R]
    (members : J → Finset R) (rows : Finset R) (live : Finset J) {d h : ℕ}
    (degree : ∀ r, (univ.filter fun j => r ∈ members j).card ≤ d)
    (exists_live : 0 < live.card) (budget : rows.card * d ≤ live.card * h) :
    ∃ j ∈ live, (rows.filter fun r => r ∈ members j).card ≤ h := by
  by_contra! hn
  have ht := total_degree live rows (fun j r => r ∈ members j) d
    (fun r _ => (card_le_card (filter_subset_filter _ (subset_univ live))).trans (degree r))
  have hl := sum_lt_sum_of_nonempty (card_pos.mp exists_live) hn
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  exact (not_lt_of_ge (ht.trans budget)) hl

/-- The number of disjoint row blocks containing at least b pins. -/
theorem row_load {R X : Type} [Fintype R] [DecidableEq R]
    (row : X → Option R) (P : Finset X) (b : ℕ) :
    (univ.filter fun r => b ≤ (P.filter fun p => row p = some r).card).card * b ≤
      P.card := by
  rw [← mul_one P.card]
  refine many_neighbors univ P (fun r p => row p = some r) 1 b ?_
  intro x _
  exact card_le_one.mpr (fun _ hu _ hv =>
    Option.some.inj ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2))

variable {R J X : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [DecidableEq X]

/-- Every small collection of rows avoids many terms. The denominator
is cleared to handle odd m without a rounding convention. -/
def Gap (members : J → Finset R) (K m : ℕ) : Prop :=
  ∀ H : Finset R, H.card ≤ K →
    m ≤ 2 * (univ.filter fun j => Disjoint (members j) H).card

theorem surviving_term (row : X → Option R) (P : Finset X)
    (members : J → Finset R) (aux : J → Finset X)
    {K m D b d h u : ℕ} (gap : Gap members K m)
    (deg : ∀ r, (univ.filter fun j => r ∈ members j).card ≤ d)
    (pairs : ∀ p, (univ.filter fun j => p ∈ aux j).card ≤ u)
    (small : P.card ≤ D) (pos : 0 < b) (mark : D ≤ K*b)
    (mp : 0 < m) (cost : 4*D*u ≤ m) (allow : 4*D*d ≤ m*h) :
    ∃ j : J,
      (∀ r ∈ members j, (P.filter fun p => row p = some r).card < b) ∧
      (∀ p ∈ P, p ∉ aux j) ∧
      ((members j).filter fun r => 0 < (P.filter fun p => row p = some r).card).card ≤ h := by
  let load := fun r : R => (P.filter fun p => row p = some r).card
  let H := univ.filter fun r => b ≤ load r
  have hH : H.card ≤ K := Nat.le_of_mul_le_mul_right
    ((row_load row P b).trans (small.trans mark)) pos
  let live := univ.filter fun j => Disjoint (members j) H
  have mass : m ≤ 2*live.card := gap H hH
  let hit := univ.filter fun j => 1 ≤ (P.filter fun p => p ∈ aux j).card
  have cut : hit.card * 1 ≤ P.card * u :=
    many_neighbors univ P (fun j p => p ∈ aux j) u 1 (fun p _ => pairs p)
  have left : m ≤ 4*(live \ hit).card := by
    have : live.card ≤ (live \ hit).card + hit.card := card_le_card_sdiff_add_card
    linarith only [this, mass, cut, cost, Nat.mul_le_mul_right u small]
  let touched := univ.filter fun r => 1 ≤ load r
  have hcard : touched.card * 1 ≤ P.card := row_load row P 1
  have budget : touched.card*d ≤ (live \ hit).card*h := by
    have hc : touched.card ≤ D := by omega
    linarith only [Nat.mul_le_mul_right d hc, allow, Nat.mul_le_mul_right h left]
  obtain ⟨j, hgood, hcount⟩ := few_pins members touched (live \ hit) deg (by omega) budget
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hgood
  refine ⟨j, ?_, ?_, ?_⟩
  · intro r hr
    by_contra! bad
    exact disjoint_left.mp (mem_filter.mp hl).2 hr (mem_filter.mpr ⟨mem_univ r, bad⟩)
  · intro p hp hpa
    exact hn (mem_filter.mpr ⟨mem_univ j, card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,hpa⟩⟩⟩)
  · exact le_trans (card_le_card (by
      intro r hr
      obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ r,hr2⟩,hr1⟩)) hcount

/- Public functions. Raw coordinates are individual row bits or auxiliary bits.
The latter include the private guards and the two-way comparisons. -/

abbrev Wire (R E : Type) (b : ℕ) := (R × Block b) ⊕ E

def owner {R E : Type} {b : ℕ} : Wire R E b → Option R
  | .inl (r, _) => some r
  | .inr _ => none

structure System (R J E : Type) (b : ℕ) where
  members : J → Finset R
  color : J → R → Color b
  aux : J → Finset E
  value : J → E → Bool

namespace System

variable {E : Type} [DecidableEq E] {b : ℕ}
  (G : System R J E b) (χ : Input (Block b) → Color b)
  (base : Color b → Input (Block b))

def word (x : Input (Wire R E b)) (r : R) : Input (Block b) :=
  fun i => x (.inl (r,i))

def auxWires (j : J) : Finset (Wire R E b) :=
  (G.aux j).image Sum.inr

def support (j : J) : Finset (Wire R E b) :=
  ((G.members j ×ˢ (univ : Finset (Block b))).image Sum.inl) ∪ G.auxWires j

def exceptions (j : J) (x : Input (Wire R E b)) : Finset R :=
  (G.members j).filter fun r => word x r ≠ base (G.color j r)

def Pass (h : ℕ) (j : J) (x : Input (Wire R E b)) : Prop :=
  (∀ r ∈ G.members j, χ (word x r) = G.color j r) ∧
  (G.exceptions base j x).card ≤ h ∧
  ∀ e ∈ G.aux j, x (.inr e) = G.value j e

noncomputable def oracle (h : ℕ) (x : Input (Wire R E b)) : Bool := by
  classical
  exact decide (∃ j, G.Pass χ base h j x)

omit [Fintype R] [DecidableEq R] [DecidableEq J] [DecidableEq E] in
theorem oracle_spec (h : ℕ) (x : Input (Wire R E b)) :
    G.oracle χ base h x = true ↔ ∃ j, G.Pass χ base h j x := by
  simp [oracle]

omit [Fintype R] [Fintype J] [DecidableEq J] in
theorem support_size (j : J) :
    (G.support j).card ≤ (G.members j).card * (8*b) + (G.aux j).card := by
  apply le_trans (card_union_le _ _)
  simpa [auxWires, Block, card_product] using
    Nat.add_le_add (card_image_le (s := G.members j ×ˢ (univ : Finset (Block b)))
      (f := (Sum.inl : R × Block b → Wire R E b)))
      (card_image_le (s := G.aux j) (f := (Sum.inr : E → Wire R E b)))

omit [Fintype R] [Fintype J] [DecidableEq J] in
theorem transfer {j : J} {x y : Input (Wire R E b)} {h : ℕ}
    (hx : G.Pass χ base h j x) (eq : Agrees (G.support j) y x) :
    G.Pass χ base h j y := by
  have hw : ∀ r ∈ G.members j, word y r = word x r := by
    intro r hr
    funext i
    exact eq (.inl (r,i)) (mem_union_left _ (mem_image_of_mem _
      (mem_product.mpr ⟨hr, mem_univ i⟩)))
  have he : G.exceptions base j y = G.exceptions base j x := by
    exact filter_congr (fun r hr => by rw [hw r hr])
  exact ⟨fun r hr => (congrArg χ (hw r hr)).trans (hx.1 r hr),
    he.symm ▸ hx.2.1,
    fun e hz => (eq _ (mem_union_right _ (mem_image_of_mem Sum.inr hz))).trans (hx.2.2 e hz)⟩

omit [Fintype R] [DecidableEq J] in
theorem pair_degree {u : ℕ}
    (pairs : ∀ e, (univ.filter fun j => e ∈ G.aux j).card ≤ u)
    (p : Wire R E b) :
    (univ.filter fun j => p ∈ G.auxWires j).card ≤ u := by
  cases p with
  | inl z => simp [auxWires]
  | inr e => simpa [auxWires] using pairs e


omit [Fintype R] [Fintype J] [DecidableEq J] in
theorem fill_row (j : J) (x : Input (Wire R E b)) (P : Finset (Wire R E b))
    (extend : ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ c : Color b, ∃ y, Agrees S y x ∧ χ y = c)
    (normal : ∀ c, χ (base c) = c)
    (light : ∀ r ∈ G.members j, (P.filter fun p => owner p = some r).card < b)
    (r : R) :
    ∃ y : Input (Block b),
      (∀ i, Sum.inl (r,i) ∈ P → y i = word x r i) ∧
      (r ∈ G.members j → χ y = G.color j r) ∧
      (r ∈ G.members j → (P.filter fun p => owner p = some r).card = 0 →
        y = base (G.color j r)) := by
  by_cases hr : r ∈ G.members j
  swap
  · exact ⟨word x r, fun _ _ => rfl, by simp [hr]⟩
  let S := univ.filter (fun i : Block b => Sum.inl (r,i) ∈ P)
  have hp : S.card ≤ (P.filter fun p => owner p = some r).card := by
    apply card_le_card_of_injOn (fun i => Sum.inl (r,i))
    · exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2
  by_cases hz : (P.filter fun p => owner p = some r).card = 0
  · refine ⟨base (G.color j r), ?_, fun _ => normal _, fun _ _ => rfl⟩
    intro i hi
    have hlt := card_pos.mpr (show S.Nonempty from ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
    omega
  obtain ⟨y,hy,hy'⟩ := extend S (hp.trans (light r hr).le) (word x r) (G.color j r)
  exact ⟨y, fun i hi => hy i (mem_filter.mpr ⟨mem_univ _, hi⟩), fun _ => hy',
    fun _ h0 => (hz h0).elim⟩

theorem dense {K m D d h W u : ℕ}
    (gap : Gap G.members K m)
    (deg : ∀ r, (univ.filter fun j => r ∈ G.members j).card ≤ d)
    (pairs : ∀ e, (univ.filter fun j => e ∈ G.aux j).card ≤ u)
    (width : ∀ j, (G.members j).card * (8*b) + (G.aux j).card ≤ W)
    (pos : 0 < b) (mark : D ≤ K*b) (mp : 0 < m)
    (cost : 4*D*u ≤ m) (allow : 4*D*d ≤ m*h)
    (extend : ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ c : Color b, ∃ y, Agrees S y x ∧ χ y = c)
    (normal : ∀ c, χ (base c) = c) :
    DenseOne (G.oracle χ base h) D W := by
  intro P hP x
  obtain ⟨j,light,free,few⟩ := surviving_term owner P G.members G.auxWires gap deg
    (G.pair_degree pairs) hP pos mark mp cost allow
  choose w hw using G.fill_row χ base j x P extend normal light
  let y : Input (Wire R E b) := fun p => match p with
    | .inl (r,i) => w r i
    | .inr e => if e ∈ G.aux j then G.value j e else x (.inr e)
  have wy : ∀ r, word y r = w r := fun _ => rfl
  refine ⟨G.support j, (G.support_size j).trans (width j), y, ?_, ?_⟩
  · intro p hp
    cases p with
    | inl z => exact (hw z.1).1 z.2 hp
    | inr e =>
      have he : e ∉ G.aux j := fun h => free _ hp (mem_image_of_mem Sum.inr h)
      simp [y,he]
  intro z hz
  apply (G.oracle_spec χ base h z).2
  refine ⟨j, G.transfer χ base ?_ hz⟩
  refine ⟨fun r hr => by rw [wy]; exact (hw r).2.1 hr, ?_, ?_⟩
  · refine le_trans (card_le_card ?_) few
    intro r hr
    obtain ⟨hrm,he⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hrm, Nat.pos_of_ne_zero ?_⟩
    intro h0
    exact he ((wy r).trans ((hw r).2.2 hrm h0))
  · intro e he
    simp [y,he]

/-- A uniform-error obstruction for the actual Boolean event oracle.
No promise about the hypothesis, its query order or its labels is made. -/
theorem lower [Fintype E] {K m D d h W B u : ℕ}
    (gap : Gap G.members K m)
    (deg : ∀ r, (univ.filter fun j => r ∈ G.members j).card ≤ d)
    (pairs : ∀ e, (univ.filter fun j => e ∈ G.aux j).card ≤ u)
    (width : ∀ j, (G.members j).card * (8*b) + (G.aux j).card ≤ W)
    (gsize : ∀ j, B ≤ (G.aux j).card)
    (rare : 2 * Fintype.card J ≤ 2^B)
    (pos : 0 < b) (mark : D ≤ K*b) (mp : 0 < m)
    (cost : 4*D*u ≤ m) (allow : 4*D*d ≤ m*h)
    (extend : ∀ S : Finset (Block b), S.card ≤ b →
      ∀ x : Input (Block b), ∀ c : Color b, ∃ y, Agrees S y x ∧ χ y = c)
    (normal : ∀ c, χ (base c) = c)
    (t : Tree (Wire R E b)) (small : 4 * t.leaves ≤ 2^D) :
    Fintype.card (Input (Wire R E b)) ≤
      4 * (univ.filter fun x => (t.run x != G.oracle χ base h x) = true).card * 2 ^ W := by
  classical
  have hd := G.dense χ base gap deg pairs width pos mark mp cost allow extend normal
  let pinVal : J → Input (Wire R E b) := fun j p => Sum.elim (fun _ => false) (G.value j) p
  refine guard_error (G.Pass χ base h) B G.auxWires pinVal ?_ ?_ rare (G.oracle_spec χ base h) hd t small
  · intro j x hx i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact hx.2.2 e he
  · intro j
    rw [auxWires, card_image_of_injective _ Sum.inr_injective]
    exact gsize j

end System

/-- An ordinary finite tree for p. We do not require its leaves to be distinct. -/
def Builds (p : Input I → Prop) (L : ℕ) : Prop :=
  ∃ t : Tree I, t.leaves ≤ L ∧ ∀ x, t.run x = true ↔ p x

def Tree.otherwise (t u : Tree I) : Tree I :=
  match t with
  | .leaf false => u
  | .leaf true => .leaf true
  | .ask i l r => .ask i (l.otherwise u) (r.otherwise u)

omit [DecidableEq I] [Fintype I] in
theorem Tree.leaves_pos (t : Tree I) : 0 < t.leaves := by
  induction t with
  | leaf v => exact Nat.zero_lt_one
  | ask i l r hl _ => exact Nat.add_pos_left hl _

omit [DecidableEq I] [Fintype I] in
theorem Tree.or_size (t u : Tree I) : (t.otherwise u).leaves ≤ t.leaves * u.leaves := by
  induction t with
  | leaf v =>
    cases v
    · simp [otherwise, leaves]
    · simpa [otherwise, leaves] using u.leaves_pos
  | ask i l r hl hr =>
    simpa only [otherwise, leaves, add_mul] using Nat.add_le_add hl hr

omit [DecidableEq I] [Fintype I] in
theorem Tree.or_eval (t u : Tree I) (x : Input I) :
    (t.otherwise u).run x = true ↔ t.run x = true ∨ u.run x = true := by
  induction t with
  | leaf v => cases v <;> simp [otherwise, run]
  | ask i l r hl hr => cases h : x i <;> simp [otherwise, run, h, hl, hr]

omit [DecidableEq I] [Fintype I] in
theorem Builds.seq {p q : Input I → Prop} {L N : ℕ}
    (hp : Builds p L) (hq : Builds q N) : Builds (fun x => p x ∨ q x) (L*N) := by
  obtain ⟨t,ht,ht'⟩ := hp
  obtain ⟨u,hu,hu'⟩ := hq
  exact ⟨t.otherwise u, (t.or_size u).trans (Nat.mul_le_mul ht hu),
    fun x => by simp only [Tree.or_eval, ht', hu']⟩

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem build_union (F : J → Input I → Prop) (S : Finset J) (L : ℕ)
    (ok : ∀ j ∈ S, Builds (F j) L) :
    Builds (fun x => ∃ j ∈ S, F j x) (L ^ S.card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.leaf false, by simp [Tree.leaves], by simp [Tree.run]⟩
  | @insert j S hj ih =>
  have hr := ih (fun i hi => ok i (mem_insert_of_mem hi))
  have hu := (ok j (mem_insert_self j S)).seq hr
  simpa [card_insert_of_not_mem hj, pow_succ', or_and_right, exists_or] using hu

omit [DecidableEq I] [Fintype I] in
theorem Builds.branch {p q a : Input I → Prop} {l r n : ℕ} (i : I)
    (hl : Builds p l) (hr : Builds q r) (cap : l+r ≤ n)
    (lo : ∀ x, x i = false → (p x ↔ a x))
    (hi : ∀ x, x i = true → (q x ↔ a x)) : Builds a n := by
  obtain ⟨s,hs,hs'⟩ := hl
  obtain ⟨t,ht,ht'⟩ := hr
  refine ⟨.ask i s t, (Nat.add_le_add hs ht).trans cap, ?_⟩
  intro x
  cases h : x i with
  | false => simpa [Tree.run, h, hs'] using lo x h
  | true => simpa [Tree.run, h, ht'] using hi x h

omit [Fintype I] in
theorem next_bit (i : I) (S : Finset I) (P : Finset (Input I))
    (v : Bool) (x : Input I) (hx : x i = v) :
    (∃ y ∈ P.filter (fun y => y i = v), Agrees S x y) ↔
    ∃ y ∈ P, Agrees (insert i S) x y := by
  simp [Agrees, hx, eq_comm (a := v), and_assoc]

omit [Fintype I] in
theorem trie (S : Finset I) (P : Finset (Input I)) :
    Builds (fun x => ∃ y ∈ P, Agrees S x y) (1+S.card*P.card) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    exact ⟨.leaf (decide P.Nonempty), by simp [Tree.leaves],
      by simp [Tree.run, Agrees, Finset.Nonempty]⟩
  | @insert i S hi ih =>
  obtain hP | hP := P.eq_empty_or_nonempty
  · subst P
    exact ⟨.leaf false, by simp [Tree.leaves], by simp [Tree.run]⟩
  refine Builds.branch i (ih (P.filter fun y => y i = false))
    (ih (P.filter fun y => y i = true)) ?_ (next_bit i S P false) (next_bit i S P true)
  have h := filter_card_add_filter_neg_card_eq_card (s := P) (fun y => y i = false)
  simp at h
  rw [card_insert_of_not_mem hi]
  linarith only [card_pos.mpr hP, congrArg (fun n => S.card*n) h]

omit [DecidableEq I] [Fintype I] in
theorem builds_mono {p q : Input I → Prop} {L M : ℕ} (hp : Builds p L)
    (cap : L ≤ M) (eq : ∀ x, p x ↔ q x) : Builds q M := by
  obtain ⟨t,ht,he⟩ := hp
  exact ⟨t, ht.trans cap, fun x => (he x).trans (eq x)⟩

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem without_loser (F : J → Input I → Prop) (S : Finset J) (j : J) (i : I) (v : Bool)
    {k : J} (hk : k ∈ S) (hneq : k ≠ j) (lose : ∀ x, F j x → x i = v → F k x)
    (x : Input I) (hx : x i = v) :
    (∃ a ∈ S.erase j, F a x) ↔ ∃ a ∈ S, F a x := by
  constructor
  · rintro ⟨a,ha,hy⟩
    exact ⟨a, (mem_erase.mp ha).2,hy⟩
  · rintro ⟨a,ha,hy⟩
    by_cases he : a = j
    · exact ⟨k, mem_erase.mpr ⟨hneq, hk⟩, lose x (he ▸ hy) hx⟩
    exact ⟨a, mem_erase.mpr ⟨he, ha⟩, hy⟩

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem duel_budget (S : Finset J) {j k : J} (hj : j ∈ S) (hk : k ∈ S)
    (C : ℕ) :
    2 ^ (S.erase j).card * C + 2 ^ (S.erase k).card * C ≤ 2 ^ S.card * C := by
  rw [card_erase_of_mem hj, card_erase_of_mem hk, ← add_mul, ← two_mul, ← pow_succ',
    Nat.sub_add_cancel (card_pos.mpr ⟨j,hj⟩)]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem tournament {C : Type} [Fintype C] [DecidableEq C]
    (F : J → Input I → Prop) (S : Finset J) (cluster : J → C)
    (pairs : ∀ j k, j ≠ k → cluster j = cluster k →
      ∃ i v, (∀ x, F j x → x i = v → F k x) ∧ (∀ x, F k x → x i = !v → F j x))
    {L : ℕ} (pos : 1 ≤ L) (localTree : ∀ j, Builds (F j) L) :
    Builds (fun x => ∃ j ∈ S, F j x) (2^S.card * L ^ Fintype.card C) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases small : S.card ≤ Fintype.card C
  · have hu := build_union F S L (fun j _ => localTree j)
    apply builds_mono hu _ (fun _ => Iff.rfl)
    exact (Nat.pow_le_pow_right pos small).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have bad : ¬ Set.InjOn cluster ↑S := by
    intro good
    exact small ((card_le_card_of_injOn cluster (t := univ) (fun _ _ => mem_univ _) good).trans
      (card_univ.le))
  unfold Set.InjOn at bad
  push_neg at bad
  obtain ⟨j,hj,k,hk,heq,hne⟩ := bad
  obtain ⟨i,v,hj',hk'⟩ := pairs j k hne heq
  have lj := ih (S.erase j) (erase_ssubset hj)
  have lk := ih (S.erase k) (erase_ssubset hk)
  cases v with
  | false =>
    exact Builds.branch i lj lk (duel_budget S hj hk _)
      (without_loser F S j i false hk hne.symm hj') (without_loser F S k i true hj hne hk')
  | true =>
    exact Builds.branch i lk lj (duel_budget S hk hj _)
      (without_loser F S k i false hj hne hk') (without_loser F S j i true hk hne.symm hj')

omit [Fintype I] in
theorem read_on (S : Finset I) (ok F : Input I → Prop) (L : ℕ)
    (after : ∀ a, ∃ t : Tree I, t.leaves ≤ L ∧
      ∀ x, ok x → Agrees S x a → (t.run x = true ↔ F x)) :
    ∃ t : Tree I, t.leaves ≤ 2 ^ S.card * L ∧
      ∀ x, ok x → (t.run x = true ↔ F x) := by
  induction S using Finset.induction_on generalizing ok with
  | empty => simpa [Agrees] using after (fun _ => false)
  | @insert i S hi ih =>
  have sub (v : Bool) : ∃ t : Tree I, t.leaves ≤ 2^S.card * L ∧
      ∀ x, (x i = v ∧ ok x) → (t.run x = true ↔ F x) := by
    apply ih (fun x => x i = v ∧ ok x)
    intro a
    obtain ⟨t, hsize, ht⟩ := after (fun j => if j = i then v else a j)
    refine ⟨t,hsize,?_⟩
    intro x hx ha
    apply ht x hx.2
    intro j hj
    by_cases h : j = i
    · simpa [h] using hx.1
    · simpa [h] using ha j ((mem_insert.mp hj).resolve_left h)
  obtain ⟨l,hl,hl'⟩ := sub false
  obtain ⟨r,hr,hr'⟩ := sub true
  refine ⟨.ask i l r, ?_, ?_⟩
  · rw [Tree.leaves, card_insert_of_not_mem hi, pow_succ', mul_assoc, two_mul]
    exact Nat.add_le_add hl hr
  intro x hx
  cases e : x i with
  | false => simpa [Tree.run,e] using hl' x ⟨e,hx⟩
  | true => simpa [Tree.run,e] using hr' x ⟨e,hx⟩

theorem changes {Y : Type} [DecidableEq Y] [Fintype Y] (I : Finset X)
    (a : X → Y) (h : ℕ) :
    ∃ pool : Finset (X → Y), pool.card ≤ (1 + I.card * Fintype.card Y)^h ∧
      ∀ f : X → Y, (∀ i, i ∉ I → f i = a i) →
        (I.filter fun i => f i ≠ a i).card ≤ h → f ∈ pool := by
  classical
  induction h with
  | zero =>
    refine ⟨{a}, by simp, ?_⟩
    intro f out cost
    apply mem_singleton.mpr
    funext i
    by_cases hi : i ∈ I
    · by_contra bad
      have hc := card_pos.mpr (show (I.filter fun i => f i ≠ a i).Nonempty from
        ⟨i, mem_filter.mpr ⟨hi,bad⟩⟩)
      omega
    · exact out i hi
  | succ h ih =>
  obtain ⟨pool,size,found⟩ := ih
  let updateSet := fun f : X → Y =>
    insert f ((I ×ˢ (univ : Finset Y)).image (fun iy => Function.update f iy.1 iy.2))
  refine ⟨pool.biUnion updateSet, ?_, ?_⟩
  · apply le_trans card_biUnion_le
    have hu : ∀ f ∈ pool, (updateSet f).card ≤ 1 + I.card * Fintype.card Y := by
      intro f _
      apply le_trans (card_insert_le _ _)
      rw [add_comm 1]
      exact Nat.add_le_add_right (card_image_le.trans (by rw [card_product,card_univ])) _
    apply le_trans (sum_le_card_nsmul pool (fun f => (updateSet f).card) _ hu)
    rw [nsmul_eq_mul, Nat.cast_id, pow_succ]
    exact Nat.mul_le_mul_right _ size
  intro f out cost
  by_cases early : (I.filter fun i => f i ≠ a i).card ≤ h
  · exact mem_biUnion.mpr ⟨f,found f out early,mem_insert_self _ _⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I.filter fun i => f i ≠ a i).card by omega)
  let g := Function.update f i (a i)
  have hg : ∀ j, j ∉ I → g j = a j := by
    intro j hj
    have hji : j ≠ i := fun e => hj (e.symm ▸ (mem_filter.mp hi).1)
    simpa [g, hji] using out j hj
  have sub : (I.filter fun j => g j ≠ a j) ⊆ (I.filter fun j => f j ≠ a j).erase i := by
    intro j hj
    obtain ⟨hm,hne⟩ := mem_filter.mp hj
    have hji : j ≠ i := by
      intro e
      subst j
      simp [g] at hne
    exact mem_erase.mpr ⟨hji,mem_filter.mpr ⟨hm,by simpa [g,hji] using hne⟩⟩
  have hk := card_le_card sub
  rw [card_erase_of_mem hi] at hk
  refine mem_biUnion.mpr ⟨g, found g hg (by omega), mem_insert_of_mem (mem_image.mpr ?_)⟩
  exact ⟨(i,f i), mem_product.mpr ⟨(mem_filter.mp hi).1,mem_univ _⟩, by simp [g]⟩

namespace System

variable {E : Type} [DecidableEq E] {b : ℕ}
  (G : System R J E b) (χ : Input (Block b) → Color b)
  (base : Color b → Input (Block b))

omit [Fintype R] [Fintype J] [DecidableEq J] in
/-- Every satisfying support assignment can be represented by the
canonical row words, at most h replacements and the required auxiliary bits. -/
theorem single (h : ℕ) (j : J) {w W : ℕ} (hrows : (G.members j).card ≤ w)
    (hwidth : (G.support j).card ≤ W) :
    Builds (G.Pass χ base h j) (1 + W * (1 + w*2^(8*b))^h) := by
  classical
  let a := fun r => base (G.color j r)
  obtain ⟨pool,size,found⟩ := changes (G.members j) a h
  let gen : (R → Input (Block b)) → Input (Wire R E b) :=
    fun f => Sum.elim (fun z => f z.1 z.2) (G.value j)
  let patterns := (pool.image gen).filter (G.Pass χ base h j)
  refine builds_mono (trie (G.support j) patterns) ?_ ?_
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul hwidth
    apply le_trans ((card_filter_le _ _).trans (card_image_le.trans size))
    simp only [Input, Block, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrows) _) _
  intro x
  constructor
  · rintro ⟨y,hy,hyx⟩
    exact G.transfer χ base (mem_filter.mp hy).2 hyx
  intro hx
  let f := fun r => if r ∈ G.members j then word x r else a r
  have hf : f ∈ pool := by
    apply found f (by intro i hi; simp [f, hi])
    have he : ((G.members j).filter fun r => f r ≠ a r) = G.exceptions base j x := by
      exact filter_congr (fun r hr => by simp [f,hr,a])
    rw [he]
    exact hx.2.1
  have hxy : Agrees (G.support j) x (gen f) := by
    intro i hi
    rcases mem_union.mp hi with hrow | he
    · obtain ⟨⟨r,k⟩,hr,rfl⟩ := mem_image.mp hrow
      have hm : r ∈ G.members j := (mem_product.mp hr).1
      simp [gen, f, hm, word]
    · obtain ⟨e,haux,rfl⟩ := mem_image.mp he
      exact hx.2.2 e haux
  refine ⟨gen f, mem_filter.mpr ⟨mem_image_of_mem _ hf, ?_⟩, hxy⟩
  exact G.transfer χ base hx (fun i hi => (hxy i hi).symm)

end System
end UniformBarrier
