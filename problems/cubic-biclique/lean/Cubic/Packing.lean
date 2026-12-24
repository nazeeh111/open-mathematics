import Cubic.PackSite

/-! Pack successive pairs in the surviving graph. Deleting a vertex changes
degrees and measures only within one step, so centres more than five steps
away retain the required radius-four conditions. -/

noncomputable section
namespace Cubic.Stability
open Finset Edges
variable {V S : Type*} [Fintype V] [DecidableEq V] {E F : Edges V} {q w : V}

namespace Packing

/-- A whole K₃,₃ in a subgraph already exhausts all six degrees in E. -/
private theorem lift_component (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3)
    (h : F ⊆ E) (hq : InK33 F q) : InK33 E q := by
  obtain ⟨A,B,hq,ca,cb,dis,ha,hb⟩ := hq
  have eq {a : V} {T : Finset V} (ct : T.card = 3) (ht : F.nbr a = T) : E.nbr a = T := by
    have sub : F.nbr a ⊆ E.nbr a := fun _ hv => mem_nbr.mpr ((mem_nbr.mp hv).mono h)
    have hc : (E.nbr a).card ≤ (F.nbr a).card := by
      rw [card_nbr he,ht,ct]
      exact hd a
    exact (eq_of_subset_of_card_le sub hc).symm.trans ht
  exact ⟨A,B,hq,ca,cb,dis,fun a h => eq cb (ha a h),fun b h => eq ca (hb b h)⟩

private theorem good_drop (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3)
    (hg : Good E q) (hw : q ∉ ball E w 5) : Good (E.drop w) q := by
  refine ⟨fun h => hg.1 (lift_component he hd (drop_sub E w) h),?_⟩
  intro v hv
  have h := ball_mono (drop_sub E w) q 4 hv
  obtain ⟨hne,hn⟩ := far_of_miss hw h
  exact ⟨(deg_drop_far he hne hn).trans (hg.2 v h).1,
    fun ht => (hg.2 v h).2 (ht.mono (drop_sub E w))⟩

private theorem uniform_drop {m : V → S → ℝ} {μ : S → ℝ}
    (hw : q ∉ ball E w 5) (hm : ∀ v ∈ ball E q 4, m v = μ) (W : Matrix S S ℝ) (x : S) :
    ∀ v ∈ ball (E.drop w) q 4, after E W μ m w x v = μ := by
  intro v hv
  have h := ball_mono (drop_sub E w) q 4 hv
  obtain ⟨hne,hn⟩ := far_of_miss hw h
  rw [after,if_neg hne,if_neg hn,hm v h]

/-- Choose all pairs independently of the measures and spins. Each step
removes at most two radius-five balls of candidate centres. -/
theorem pack_good (W : Matrix S S ℝ) (μ : S → ℝ) (Q : Finset V)
    (he : E.Simple) (hd : ∀ i, E.deg i ≤ 3) (hg : ∀ q ∈ Q, Good E q) :
    ∃ n : ℕ, Q.card ≤ 188 * n ∧ ∀ m : V → S → ℝ,
      (∀ q ∈ Q, ∀ v ∈ ball E q 4, m v = μ) → Plan W μ E m n := by
  induction Q using Finset.strongInductionOn generalizing E with
  | _ Q ih =>
    by_cases empty : Q = ∅
    · subst Q
      exact ⟨0,Nat.zero_le _,fun m _ => Plan.done E m⟩
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨t,hs⟩ := site he (hg w hw) μ
    have hd' (i : V) : (E.drop w).deg i ≤ 3 := (deg_mono (drop_sub E w) i).trans (hd i)
    let D := ball E w 5 ∪ ball (E.drop w) t 5
    have cd : D.card ≤ 188 := by
      apply (card_union_le _ _).trans
      have hw' := ball_bound he hd w 5
      have ht' := ball_bound (he.drop w) hd' t 5
      omega
    have sub : Q \ D ⊂ Q :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hw)).2 (mem_union.mpr (.inl (ball_self E w 5)))⟩
    have far (q : V) (hq : q ∈ Q \ D) : q ∉ ball E w 5 ∧ q ∉ ball (E.drop w) t 5 :=
      not_or.mp (fun h => (mem_sdiff.mp hq).2 (mem_union.mpr h))
    have good (q : V) (hq : q ∈ Q \ D) : Good ((E.drop w).drop t) q :=
      good_drop (he.drop w) hd' (good_drop he hd (hg q (mem_sdiff.mp hq).1)
        (far q hq).1) (far q hq).2
    obtain ⟨n,hn,tail⟩ := ih (Q \ D) sub ((he.drop w).drop t)
      (fun i => (deg_mono (drop_sub (E.drop w) t) i).trans (hd' i)) good
    refine ⟨n+1,?_,?_⟩
    · have : Q.card ≤ (Q \ D).card + D.card := card_le_card_sdiff_add_card
      omega
    · intro m hm
      refine Plan.step (hs m (hm w hw)) ?_
      intro x y
      apply tail
      intro q hq
      obtain ⟨a,b⟩ := far q hq
      exact uniform_drop b (uniform_drop a (hm q (mem_sdiff.mp hq).1) W x) W y

private theorem on_triangle (he : E.Simple) (ht : E.Tri w) : ∃ T ∈ E.triangles, w ∈ T := by
  obtain ⟨u,v,hwu,hwv,huv⟩ := ht
  refine ⟨{w,u,v},mem_triangles.mpr ⟨?_,?_⟩,mem_insert_self _ _⟩
  · rw [card_insert_of_not_mem (by simp [hwu.ne he,hwv.ne he]),card_pair (huv.ne he)]
  · intro i hi j hj hij
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | exact hwu | exact hwv | exact huv |
        exact hwu.symm | exact hwv.symm | exact huv.symm

end Packing
open Packing

/-- A triangle excludes at most three radius-four balls. A pair excludes
at most two radius-five balls, even while the measures change. -/
theorem packing (he : E.Simple) (h3 : E.CubicGraph) (W : Matrix S S ℝ) (μ : S → ℝ) :
    ∃ n : ℕ, Plan W μ E (fun _ => μ) n ∧
      outsideCount E ≤ 138 * E.triangles.card + 188 * n := by
  classical
  let A := univ.filter (fun w => ¬ InK33 E w)
  let near := fun T : Finset V => T.biUnion (fun u => ball E u 4)
  let D := E.triangles.biUnion near
  have hd (i : V) : E.deg i ≤ 3 := (h3 i).le
  have cd : D.card ≤ 138 * E.triangles.card := by
    apply union_bound
    intro T hT
    have h : (T.biUnion (fun u => ball E u 4)).card ≤ 46 * T.card := by
      apply union_bound
      intro u _
      have := ball_bound he hd u 4
      omega
    rw [(mem_triangles.mp hT).1] at h
    exact h
  have hg (q : V) (hq : q ∈ A \ D) : Good E q := by
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    refine ⟨(mem_filter.mp hq).2,fun v hv => ⟨h3 v,?_⟩⟩
    intro ht
    obtain ⟨T,hT,hvT⟩ := on_triangle he ht
    exact hn (mem_biUnion.mpr ⟨T,hT,mem_biUnion.mpr ⟨v,hvT,ball_symm hv⟩⟩)
  obtain ⟨n,hn,h⟩ := pack_good W μ (A \ D) he hd hg
  refine ⟨n,h (fun _ => μ) (fun _ _ _ _ => rfl),?_⟩
  change A.card ≤ 138 * E.triangles.card + 188 * n
  have : A.card ≤ (A \ D).card + D.card := card_le_card_sdiff_add_card
  omega

end Cubic.Stability
