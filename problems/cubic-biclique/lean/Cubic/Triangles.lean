import Cubic.SpecPairDrop
import Mathlib.Data.Finset.Powerset

/-!
Count *unordered* triangles. After deletion of a vertex, the lost
triangles correspond bijectively to edges inside its old neighbourhood.
-/
namespace Cubic.Edges
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
  {E F : Edges V} {w t : V} {T D : Finset V}

/-- Three-element sets spanning complete graphs. -/
noncomputable def triangles (E : Edges V) : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun T =>
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → E.Adj u v

theorem mem_triangles : T ∈ E.triangles ↔
    T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → E.Adj u v := by
  simp only [triangles, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem triangle_edge (ht : T ∈ E.triangles) (hw : w ∈ T) : ∃ v ∈ T, E.Adj w v := by
  obtain ⟨hcard,hcl⟩ := mem_triangles.mp ht
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.erase w).card by
    rw [card_erase_of_mem hw, hcard]; decide)
  obtain ⟨hn,hv⟩ := mem_erase.mp hv
  exact ⟨v,hv,hcl w hw v hv hn.symm⟩

@[simp] theorem triangles_empty : (∅ : Edges V).triangles = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro T ht
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by rw [(mem_triangles.mp ht).1]; decide)
  obtain ⟨_,_,he⟩ := triangle_edge ht hw
  simp [Adj] at he

/-- The residual edges which have both endpoints adjacent to w. -/
noncomputable def linkEdges (E : Edges V) (w : V) : Edges V :=
  (E.drop w).filter fun e => E.Adj w e.1 ∧ E.Adj w e.2

omit [Fintype V] in
theorem mem_linkEdges {e : V × V} (he : E.Simple) : e ∈ E.linkEdges w ↔
    e ∈ E ∧ E.Adj w e.1 ∧ E.Adj w e.2 := by
  rw [linkEdges, mem_filter, mem_drop]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,(h.2.1.ne he).symm,(h.2.2.ne he).symm⟩, h.2⟩⟩

private lemma through (he : E.Simple) :
    (E.linkEdges w).card = (E.triangles.filter (fun T => w ∈ T)).card := by
  refine card_bij (fun e _ => {w,e.1,e.2}) ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    obtain ⟨hab,ha,hb⟩ := (mem_linkEdges he).mp hab
    have ha' : w ≠ a := ha.ne he
    have hb' : w ≠ b := hb.ne he
    have h : E.Adj a b := Or.inl hab
    refine mem_filter.mpr ⟨mem_triangles.mpr ⟨?_,?_⟩,mem_insert_self _ _⟩
    · rw [card_insert_of_not_mem (by simp [ha',hb']), card_pair (h.ne he)]
    · intro i hi j hj hij
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | exact ha | exact hb | exact h |
          exact ha.symm | exact hb.symm | exact h.symm
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨hab,ha,hb⟩ := (mem_linkEdges he).mp hab
    obtain ⟨hcd,_,_⟩ := (mem_linkEdges he).mp hcd
    have ha' : a ≠ w := (ha.ne he).symm
    have hb' : b ≠ w := (hb.ne he).symm
    have hne : a ≠ b := (he _ hab).1
    have hrev : (b,a) ∉ E := (he _ hab).2
    change ({w,a,b} : Finset V) = {w,c,d} at eq
    have hac : a ∈ ({w,c,d} : Finset V) := eq ▸ (by simp : a ∈ ({w,a,b} : Finset V))
    have hbc : b ∈ ({w,c,d} : Finset V) := eq ▸ (by simp : b ∈ ({w,a,b} : Finset V))
    simp only [mem_insert, mem_singleton, ha', hb', false_or] at hac hbc
    rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact (hrev hcd).elim
    · exact (hne rfl).elim
  · intro T ht
    obtain ⟨ht,hw⟩ := mem_filter.mp ht
    obtain ⟨hc,hcl⟩ := mem_triangles.mp ht
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp (show (T.erase w).card = 2 by
      rw [card_erase_of_mem hw, hc])
    obtain ⟨haw,ha⟩ := mem_erase.mp (show a ∈ T.erase w by rw [heq]; simp)
    obtain ⟨hbw,hb⟩ := mem_erase.mp (show b ∈ T.erase w by rw [heq]; simp)
    have hwa := hcl w hw a ha haw.symm
    have hwb := hcl w hw b hb hbw.symm
    have ht' := insert_erase hw
    rw [heq] at ht'
    rcases hcl a ha b hb hab with h | h
    · exact ⟨(a,b),(mem_linkEdges he).mpr ⟨h,hwa,hwb⟩,ht'⟩
    · rw [pair_comm] at ht'
      exact ⟨(b,a),(mem_linkEdges he).mpr ⟨h,hwb,hwa⟩,ht'⟩

theorem triangles_drop (he : E.Simple) (w : V) :
    E.triangles.card = (E.drop w).triangles.card + (E.linkEdges w).card := by
  have eq : (E.drop w).triangles = E.triangles.filter fun T => w ∉ T := by
    ext T
    rw [mem_filter]
    constructor
    · intro ht
      refine ⟨mem_triangles.mpr ⟨(mem_triangles.mp ht).1,?_⟩,?_⟩
      · exact fun i hi j hj hn => (adj_drop.mp ((mem_triangles.mp ht).2 i hi j hj hn)).1
      · intro hw
        obtain ⟨_,_,h⟩ := triangle_edge ht hw
        exact (adj_drop.mp h).2.1 rfl
    · rintro ⟨ht,hw⟩
      refine mem_triangles.mpr ⟨(mem_triangles.mp ht).1,?_⟩
      exact fun i hi j hj hn => adj_drop.mpr
        ⟨(mem_triangles.mp ht).2 i hi j hj hn,fun e => hw (e ▸ hi),fun e => hw (e ▸ hj)⟩
  rw [eq, through he, add_comm, filter_card_add_filter_neg_card_eq_card]


open PairStep

/-- The edge joining the two centres is in no triangle. Each wing
contributes its unique internal edge. -/
theorem triangles_pair {S : Type*} {m : V → S → ℝ} {μ : S → ℝ}
    (hv : Valid E m μ) (hp : E.Pair w t) :
    E.triangles.card = (residual E w t).triangles.card + 2 := by
  have he := hv.simple
  have no (u : V) (h₁ : E.Adj w u) (h₂ : E.Adj t u) : False :=
    disjoint_left.mp hp.separate (mem_wing.mpr ⟨(h₂.ne he).symm,h₁⟩)
      (mem_wing.mpr ⟨(h₁.ne he).symm,h₂⟩)
  have hl : E.linkEdges w = (residual E w t).filter (internal (E.wing w t)) := by
    ext ⟨a,b⟩
    rw [mem_linkEdges he, mem_filter]
    constructor
    · rintro ⟨hab,ha,hb⟩
      have e : E.Adj a b := Or.inl hab
      have hat : a ≠ t := fun eq => no b hb (eq ▸ e)
      have hbt : b ≠ t := fun eq => no a ha (eq ▸ e.symm)
      exact ⟨mem_drop.mpr ⟨mem_drop.mpr ⟨hab,(ha.ne he).symm,(hb.ne he).symm⟩,hat,hbt⟩,
        mem_wing.mpr ⟨hat,ha⟩,mem_wing.mpr ⟨hbt,hb⟩⟩
    · exact fun h => ⟨residual_sub E w t h.1,(mem_wing.mp h.2.1).2,(mem_wing.mp h.2.2).2⟩
  have hr : (E.drop w).linkEdges t =
      (residual E w t).filter (internal (E.wing t w)) := by
    ext ⟨a,b⟩
    simp only [linkEdges,residual,mem_filter,adj_drop,internal,mem_wing]
    have := (hp.join.ne he).symm
    tauto
  have hc := pair_counts hv hp
  rw [triangles_drop he w, triangles_drop (he.drop w) t, hl, hr, hc.left, hc.right]

/-- All triangles meeting an isolated complete graph of order four
are the three-element subsets of that component. -/
theorem triangles_four (h : E.Four D) :
    E.triangles.card = (outside E D).triangles.card + 4 := by
  let meets (T : Finset V) := ∃ v ∈ T, v ∈ D
  classical
  have yes : E.triangles.filter meets = D.powersetCard 3 := by
    ext T
    rw [mem_filter, mem_powersetCard, mem_triangles]
    constructor
    · rintro ⟨⟨hc,ha⟩,u,hu,hd⟩
      refine ⟨?_,hc⟩
      intro v hv
      by_cases e : u = v
      · exact e ▸ hd
      exact ((h.2 u hd v).mp (ha u hu v hv e)).1
    · rintro ⟨hs,hc⟩
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
      exact ⟨⟨hc,fun i hi j hj hij => (h.2 i (hs hi) j).mpr ⟨hs hj,hij⟩⟩,u,hu,hs hu⟩
  have hn : (E.triangles.filter fun T => ¬ meets T) = (outside E D).triangles := by
    ext T
    rw [mem_filter]
    constructor
    · rintro ⟨ht,hm⟩
      refine mem_triangles.mpr ⟨(mem_triangles.mp ht).1,?_⟩
      intro i hi j hj hij
      have h₁ : i ∉ D := fun a => hm ⟨_,hi,a⟩
      have h₂ : j ∉ D := fun a => hm ⟨_,hj,a⟩
      rcases (mem_triangles.mp ht).2 i hi j hj hij with e | e
      · exact Or.inl (mem_filter.mpr ⟨e,h₁,h₂⟩)
      · exact Or.inr (mem_filter.mpr ⟨e,h₂,h₁⟩)
    · intro ht
      refine ⟨mem_triangles.mpr ⟨(mem_triangles.mp ht).1,?_⟩,?_⟩
      · exact fun i hi j hj hij => ((mem_triangles.mp ht).2 i hi j hj hij).mono
          (filter_subset _ _)
      · rintro ⟨i,hi,hd⟩
        obtain ⟨j,_,e⟩ := triangle_edge ht hi
        rcases e with e | e
        · exact (mem_filter.mp e).2.1 hd
        · exact (mem_filter.mp e).2.2 hd
  have heq := filter_card_add_filter_neg_card_eq_card (s := E.triangles) meets
  rw [yes, hn, card_powersetCard, h.1, add_comm] at heq
  exact heq.symm

end Cubic.Edges
