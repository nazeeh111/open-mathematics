import Monotone.MarkRounding

/-! Rows are named independently of their position sets. A mark is
removed using the original marked family, before any cancellation. -/
namespace CubeTree.RowSelection
open Finset
variable {I J : Type} [DecidableEq J] [DecidableEq I]

/-- Other marked rows already contain every member of row v. -/
def covered (R : J → Finset I) (M : Finset J) (v : J) :=
  ∀ i ∈ R v, ∃ p ∈ M, p ≠ v ∧ i ∈ R p

/-- Cancel exactly the incident marks at the indicated positions. -/
noncomputable def kept (R : J → Finset I) (A M : Finset J) (z : J → I) := by
  classical
  exact M.filter fun p => ¬∃ v ∈ A, covered R M v ∧ p ≠ v ∧ z v ∈ R p

theorem subset (R : J → Finset I) (A M : Finset J) (z : J → I) :
    kept R A M z ⊆ M := by
  classical
  exact filter_subset _ _

/-- A single statement supplies a private position for every kept row
and an uncovered position for every other row. -/
theorem outside (R : J → Finset I) (A M : Finset J) (z : J → I)
    (hz : ∀ v ∈ A, z v ∈ R v) (v : J) (hv : v ∈ A) :
    ∃ i ∈ R v, ∀ p ∈ kept R A M z, p ≠ v → i ∉ R p := by
  classical
  by_cases h : covered R M v
  · refine ⟨z v,hz _ hv,?_⟩
    intro p hp ne hin
    exact (mem_filter.mp hp).2 ⟨v,hv,h,ne,hin⟩
  unfold covered at h
  push_neg at h
  obtain ⟨i,hi,notin⟩ := h
  exact ⟨i,hi,fun p hp => notin p (subset R A M z hp)⟩

theorem surviving (R : J → Finset I) (A M : Finset J) (z : J → I)
    (hz : ∀ v ∈ A, z v ∈ R v) (v : J) (hv : v ∈ A) :
    R v ⊆ (kept R A M z).biUnion R ↔ v ∈ kept R A M z := by
  constructor
  · intro h
    obtain ⟨i,hi,unique⟩ := outside R A M z hz v hv
    obtain ⟨p,hp,found⟩ := mem_biUnion.mp (h hi)
    by_cases e : p = v
    · exact e ▸ hp
    exact False.elim (unique p hp e found)
  intro h i hi
  exact mem_biUnion.mpr ⟨v,h,hi⟩

/-- b v p is chosen in v outside p for every distinct pair. A deleted
mark forces a collision between two *different* marked rows. -/
theorem collision (R : J → Finset I) (A M : Finset J) (z : J → I)
    (b : J → J → I) (w : ∀ v ∈ A, ∀ p ∈ M, p ≠ v → b v p ∈ R v ∧ b v p ∉ R p)
    (p : J) (hp : p ∈ M) (bad : p ∉ kept R A M z) :
    ∃ v ∈ A, p ≠ v ∧ z v ∈ R p ∧ ∃ q ∈ M, q ≠ v ∧ q ≠ p ∧ b v p ∈ R q := by
  classical
  have h : ∃ v ∈ A, covered R M v ∧ p ≠ v ∧ z v ∈ R p := by
    by_contra fail
    exact bad (mem_filter.mpr ⟨hp,fail⟩)
  obtain ⟨v,hv,full,ne,inside⟩ := h
  obtain ⟨good,other⟩ := w v hv p hp ne
  obtain ⟨q,hq,nv,hb⟩ := full _ good
  exact ⟨v,hv,ne,inside,q,hq,nv,fun eq => other (eq ▸ hb),hb⟩

/-- Arbitrary edge indices allow repeated pairs from different rows.
Here the map to a paid collision need not be injective. -/
theorem afterCancellation {E : Type} (P M S : Finset J) (t : J → ℚ)
    (edges : Finset E) (u v : E → J) (y : J → ℚ) (bill : ℚ)
    (yn : ∀ j ∈ P, y j = 0 ∨ y j = 1)
    (valid : S ⊆ M) (nonneg : ∀ p ∈ P, 0 ≤ t p)
    (chosen : ∀ j, j ∈ M ↔ j ∈ P ∧ y j = 1)
    (ends : ∀ e ∈ edges, u e ∈ P ∧ v e ∈ P)
    (lost : ∀ p ∈ M, p ∉ S → ∃ e ∈ edges, u e = p ∧ v e ∈ M)
    (survive : ∑ p ∈ S, t p ≤ bill) :
    MarkRounding.obj P t edges u v (fun e => t (u e)) y ≤ bill := by
  classical
  let c (e : E) := t (u e)*y (u e)*y (v e)
  have cn : ∀ e ∈ edges, 0 ≤ c e := by
    intro e he
    obtain ⟨a,b⟩ := ends e he
    have a' := nonneg _ a
    unfold c
    rcases yn _ a with h|h <;> rcases yn _ b with k|k <;> simp [h,k,a']
  have start : ∑ p ∈ P, t p*y p = ∑ p ∈ M, t p := by
    have hm : M = P.filter (fun p => y p = 1) := by
      ext p
      simp only [mem_filter,chosen]
    rw [hm,sum_filter]
    apply sum_congr rfl
    intro p hp
    rcases yn p hp with h|h <;> simp [h]
  have strike : ∑ p ∈ M \ S, t p ≤ ∑ e ∈ edges, c e := by
    calc
      _ ≤ ∑ p ∈ M \ S, ∑ e ∈ edges, if u e = p then c e else 0 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨a,b⟩ := mem_sdiff.mp hp
        obtain ⟨e,he,source,target⟩ := lost _ a b
        have use := single_le_sum (s := edges) (f := fun k => if u k = p then c k else 0)
          (fun k hk => by by_cases h : u k = p <;> simp [h,cn _ hk]) he
        simpa [source,c,((chosen p).mp a).2,((chosen _).mp target).2] using use
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro e he
        by_cases h : u e ∈ M \ S
        · simp [h]
        simp [h,cn _ he]
  have split := sum_sdiff valid (f := t)
  unfold MarkRounding.obj
  rw [start]
  change (∑ p ∈ M, t p) - (∑ e ∈ edges, c e) ≤ bill
  linarith only [strike,split,survive]


/-- The edge set lists the collisions possible for the fixed witnesses
b. The bound on separated rows is applicable only after cancellation. -/
theorem selection {E : Type} (R : J → Finset I) (A P : Finset J) (z : J → I)
    (hz : ∀ v ∈ A, z v ∈ R v)
    (b : J → J → I) (w : ∀ j ∈ A, ∀ p ∈ P, p ≠ j → b j p ∈ R j ∧ b j p ∉ R p)
    (t : J → ℚ) (nonneg : ∀ p ∈ P, 0 ≤ t p)
    (edges : Finset E) (u v : E → J)
    (ends : ∀ e ∈ edges, u e ∈ P ∧ v e ∈ P)
    (diff : ∀ e ∈ edges, u e ≠ v e)
    (listed : ∀ j ∈ A, ∀ p ∈ P, p ≠ j → z j ∈ R p →
      ∀ q ∈ P, q ≠ j → q ≠ p → b j p ∈ R q → ∃ e ∈ edges, u e = p ∧ v e = q)
    (B h : ℚ) (lo : 0 ≤ h) (hi : h ≤ 1)
    (bill : ∀ S ⊆ P, (∀ j ∈ A, ∃ i ∈ R j, ∀ p ∈ S, p ≠ j → i ∉ R p) →
      ∑ p ∈ S, t p ≤ B) :
    h*(∑ i ∈ P, t i) ≤ B + h^2*(∑ e ∈ edges, t (u e)) := by
  classical
  refine MarkRounding.price P t edges u v (fun e => t (u e)) diff B h lo hi ?_
  intro y hy
  let M := P.filter fun p => y p = 1
  have sub : M ⊆ P := filter_subset _ _
  have charge := bill _ ((subset R A M z).trans sub) (outside R A M z hz)
  refine afterCancellation P M (kept R A M z) t edges u v y B hy
    (subset R A M z) nonneg (fun j => by simp [M]) ends ?_ charge
  intro p hp fail
  obtain ⟨j,hj,ne,inside,q,hq,nj,np,hb⟩ :=
    collision R A M z b (fun j hj r hr => w j hj r (sub hr)) p hp fail
  obtain ⟨e,he,eu,ev⟩ := listed j hj p (sub hp) ne inside q (sub hq) nj np hb
  exact ⟨e,he,eu,ev.symm ▸ hq⟩

end CubeTree.RowSelection
