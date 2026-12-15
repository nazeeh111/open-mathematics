import Direct.Separation

/-! The three deterministic properties of a good draw, with occurrence
counts taken on the product of block indices and position indices. -/

open Finset
open scoped BigOperators
namespace Direct

variable {P B I L A : Type}

def bags [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [DecidableEq A]
    (table : (I → Bit) → L → A) (M : Finset (L × A)) : Finset (I → Bit) :=
  univ.filter fun v => ∀ i, (i,table v i) ∈ M

def ListBound [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [DecidableEq A]
    (table : (I → Bit) → L → A) (budget T : ℕ) : Prop :=
  ∀ M : Finset (L × A), M.card ≤ budget → (bags table M).card ≤ T

def Frequent [Fintype P] [DecidableEq P] [Fintype B] [Fintype I]
    (point : B → I → P) (a h : ℕ) : Prop :=
  ∀ U : Finset P, Fintype.card P ≤ U.card*a →
    2*h ≤ (univ.filter fun z : B × I => point z.1 z.2 ∈ U).card

def Admits {j Q : ℕ} (color : P → Option (Fin j)) (choice : B → Fin Q → Option (Fin j))
    (b : B) (p : P) : Prop :=
  color p ≠ none ∧ ∃ i, choice b i = color p

open scoped Classical

def Sparse [Fintype P] [Fintype B] [Fintype I] (point : B → I → P) (j Q h : ℕ) : Prop :=
  ∀ color : P → Option (Fin j),
    (∀ k, j * (univ.filter fun p => color p = some k).card ≤ 2*Fintype.card P) →
    ∀ choice : B → Fin Q → Option (Fin j),
      (univ.filter fun z : B × I => Admits color choice z.1 (point z.1 z.2)).card < h

namespace Scheme

variable {V : Type} (G : Scheme V P B L A I) [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [DecidableEq A] [DecidableEq B]

def slice (M : Finset (Row B L A)) (b : B) : Finset (L × A) :=
  (M.filter fun r => r.1 = b).image Prod.snd

def accepted (M : Finset (Row B L A)) (b : B) :=
  bags G.table (slice M b)

theorem accepted_of_mask (M : Finset (Row B L A)) (b : B) (x : V → Bit)
    (hx : G.allows M b x) : G.word b x ∈ G.accepted M b := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun i => ?_⟩
  exact mem_image.mpr ⟨G.row x (b,i),mem_filter.mpr ⟨hx i,rfl⟩,rfl⟩

theorem equal_columns (M : Finset (Row B L A)) (b : B) (i j : I)
    (eq : (fun v : G.accepted M b => v.val i) = (fun v => v.val j)) :
    Geometry.Edge G.code (G.allows M) (G.point b i) (G.point b j) := by
  refine ⟨b, fun x hx => ?_⟩
  exact congrFun eq ⟨G.word b x, G.accepted_of_mask M b x hx⟩

variable [Fintype P] {j Q T : ℕ} (M : Finset (Row B L A))

omit [Fintype P] in
/-- At most Q nonzero colors occur on a block with at most T words.
The color need only be constant between nonzero endpoints of edges. -/
theorem read_colors (color : P → Option (Fin j))
    (same : ∀ i k, color i ≠ none → color k ≠ none →
      Geometry.Edge G.code (G.allows M) i k → color i = color k)
    (b : B) (small : (G.accepted M b).card ≤ T) (room : 2^T ≤ Q) :
    ∃ list : Fin Q → Option (Fin j), ∀ i, color (G.point b i) ≠ none →
      Admits color (fun _ : B => list) b (G.point b i) := by
  classical
  have card : Fintype.card (G.accepted M b → Bit) ≤ Fintype.card (Fin Q) := by
    simp only [Fintype.card_fun, Bit, ZMod.card, Fintype.card_coe, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide) small).trans room
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le card
  let idx := fun i => ι (fun v => v.val i)
  let seen := fun a => ∃ i, idx i = a ∧ color (G.point b i) ≠ none
  let choose := fun a => if h : seen a then color (G.point b (Classical.choose h)) else none
  refine ⟨choose,fun i hi => ⟨hi,idx i,?_⟩⟩
  have h : seen (idx i) := ⟨i,rfl,hi⟩
  have ok := Classical.choose_spec h
  change choose (idx i) = _
  rw [show choose (idx i) = color (G.point b (Classical.choose h)) from dif_pos h]
  exact same _ _ ok.2 hi (G.equal_columns M b _ _ (ι.injective ok.1))

variable [Fintype B]

omit [Fintype P] [Fintype I] [DecidableEq I] [Fintype L] in
theorem block_count {budget : ℕ} :
    (univ.filter (fun b => budget < (slice M b).card)).card * budget ≤ M.card := by
  let D := univ.filter fun b => budget < (slice M b).card
  have h := sum_fiberwise M Prod.fst (fun _ => (1:ℕ))
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  change D.card * budget ≤ M.card
  have sub : (∑ _ ∈ D, budget) ≤ ∑ b ∈ D, (M.filter fun r => r.1 = b).card :=
    sum_le_sum fun b hb => le_trans (mem_filter.mp hb).2.le card_image_le
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at sub
  exact sub.trans ((sum_le_sum_of_subset (subset_univ D)).trans h.le)

omit [Fintype P] [Fintype B] in
theorem all_colors {budget : ℕ} (color : P → Option (Fin j))
    (same : ∀ i k, color i ≠ none → color k ≠ none →
      Geometry.Edge G.code (G.allows M) i k → color i = color k)
    (bound : ListBound G.table budget T) (room : 2^T ≤ Q) :
    ∃ lists : B → Fin Q → Option (Fin j), ∀ b, (slice M b).card ≤ budget →
      ∀ i, color (G.point b i) ≠ none → Admits color lists b (G.point b i) := by
  have step : ∀ b, ∃ list : Fin Q → Option (Fin j), (slice M b).card ≤ budget →
      ∀ i, color (G.point b i) ≠ none → Admits color (fun _ : B => list) b (G.point b i) := by
    intro b
    by_cases small : (slice M b).card ≤ budget
    · obtain ⟨s,hs⟩ := G.read_colors M color same b (bound (slice M b) small) room
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ => none,fun h => (small h).elim⟩
  choose list hit using step
  exact ⟨list,hit⟩

variable [DecidableEq P]

theorem small_cores {a h budget K : ℕ}
    (freq : Frequent G.point a h) (sparse : Sparse G.point j Q h)
    (bound : ListBound G.table budget T) (room : 2^T ≤ Q) (hj : 0 < j)
    (pb : 0 < budget) (cap : K*Fintype.card I ≤ h*budget)
    (cost : M.card ≤ K) : Geometry.SmallMass G.code (G.allows M) a j := by
  classical
  intro F sep small
  by_contra! large
  have sizes : ∀ S ∈ F, j*S.card ≤ (univ : Finset P).card := by simpa using small
  obtain ⟨color,mem,constant,load⟩ := Bins.colors univ F hj (Geometry.disjoint G.code (G.allows M) sep) (fun _ _ => subset_univ _) sizes
  have same : ∀ i k, color i ≠ none → color k ≠ none →
      Geometry.Edge G.code (G.allows M) i k → color i = color k := by
    intro i k hi hk edge
    obtain ⟨S,hS,si⟩ := mem_biUnion.mp ((mem i).mp hi)
    obtain ⟨U,hU,uk⟩ := mem_biUnion.mp ((mem k).mp hk)
    have eq := sep S hS U hU i si k uk (Or.inr edge)
    subst U
    exact constant S hS i si k uk
  obtain ⟨choice,hit⟩ := G.all_colors M color same bound room
  rw [card_univ] at load
  have low := sparse color load choice
  have high := freq (F.biUnion id) large.le
  let D := univ.filter fun b => budget < (slice M b).card
  have num : (D ×ˢ (univ : Finset I)).card ≤ h := by
    rw [card_product,card_univ]
    apply Nat.le_of_mul_le_mul_right _ pb
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ ((block_count M (budget := budget)).trans cost)).trans cap
  have contained : (univ.filter fun z : B × I => G.point z.1 z.2 ∈ F.biUnion id) ⊆
      (D ×ˢ (univ : Finset I)) ∪
      (univ.filter fun z : B × I => Admits color choice z.1 (G.point z.1 z.2)) := by
    intro z hz
    rcases le_or_gt (slice M z.1).card budget with ok | bad
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hit _ ok _ ((mem _).mpr (mem_filter.mp hz).2)⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,bad⟩,mem_univ _⟩)
  have total := high.trans ((card_le_card contained).trans (card_union_le _ _))
  omega

/-- A good draw works for all row selections, with no dependence
of the sampling properties on the selected mask or on satisfiability. -/
theorem block_links [Nonempty P] {a h budget K t e : ℕ}
    (freq : Frequent G.point a h) (sparse : Sparse G.point j Q h)
    (bound : ListBound G.table budget T) (room : 2^T ≤ Q) (hj : 0 < j)
    (pb : 0 < budget) (cap : K*Fintype.card I ≤ h*budget)
    (limit : Fintype.card P * a^t < (a+1)^t)
    (margin : 2*Fintype.card P < (e+1)*a) : G.Links K e t j := by
  apply G.paths_of_small_mass hj limit margin
  exact fun U cost => G.small_cores U freq sparse bound room hj pb cap cost

end Scheme
end Direct
