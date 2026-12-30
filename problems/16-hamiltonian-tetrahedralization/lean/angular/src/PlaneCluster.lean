import PlaneDrawing
import Mathlib.Data.Finset.Union

/-!
# Density in a set of unavailable sides

For a finite set E of old sides with endpoints X, include every inserted
site of a member of E. If the two poles of every expanded member belong
to X, none of the added sites is an exposed point. Three old sites of
load at most one are then forced by the drawing.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

def incident (A : Layout) (E : Finset Nat) (x : Nat) : Finset Nat :=
  E.filter fun i => ∃ q, A.site i q = x

def received (A : Layout) (D : Scene) (E : Finset Nat) (x : Nat) : Finset Nat :=
  E.filter fun i => SiteOf A D i = x

def lightSites (A : Layout) (D : Scene) (X E : Finset Nat) : Finset Nat :=
  X.filter fun x => (received A D E x).card ≤ 1

def enlarged (D : Scene) (X E : Finset Nat) : Finset Point :=
  X.image D.pos ∪ E.biUnion (fun i => (D.chain i).inner.toFinset)

/-- Incidence hypotheses on the original sites and strips. -/
structure Cluster (A : Layout) (D : Scene) (X E : Finset Nat) : Prop where
  nonempty : E.Nonempty
  blocked : ∀ i ∈ E, Denied A D i
  ends : ∀ i ∈ E, ∀ q, A.site i q ∈ X
  poles : ∀ i ∈ E, (D.chain i).inner ≠ [] →
    (D.chain i).a ∈ X.image D.pos ∧ (D.chain i).b ∈ X.image D.pos
  degree : ∀ x ∈ X, 2 < (incident A E x).card

variable {A : Layout} {D : Scene} {X E : Finset Nat} {i j k x : Nat} {q : Bool}
    {z : Point}

theorem Straight.max_two (h : Straight A D)
    (blocked : ∀ i ∈ E, Denied A D i) (x : Nat) : (received A D E x).card ≤ 2 := by
  by_contra! gt
  obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp gt
  obtain ⟨hi,eqi⟩ := Finset.mem_filter.mp a
  obtain ⟨hj,eqj⟩ := Finset.mem_filter.mp b
  obtain ⟨hk,eqk⟩ := Finset.mem_filter.mp c
  exact h.capacity (blocked i hi) (blocked j hj) (blocked k hk) ij ik jk eqi eqj eqk

namespace Cluster

theorem old (hx : x ∈ X) : D.pos x ∈ enlarged D X E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)

theorem middle (hi : i ∈ E) (hm : z ∈ (D.chain i).inner) :
    z ∈ enlarged D X E :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hm⟩)

theorem endpoint (c : Cluster A D X E) (h : Straight A D) (hi : i ∈ E) (q : Bool) :
    (D.chain i).endAt q ∈ enlarged D X E := by
  rw [(h.views _ (c.blocked i hi).1 q).origin]
  exact old (c.ends i hi q)

theorem actual (c : Cluster A D X E) (h : Straight A D) (hi : i ∈ E) (q : Bool) :
    (D.ray i q).tip ∈ enlarged D X E :=
  Strip.tip_mem (R := D.chain i) (c.endpoint h hi false) (c.endpoint h hi true)
    (fun _ hm => middle hi hm) q

/-- The degree condition forces noncollinearity even when the three
neighbors of the old site are themselves inserted sites. -/
theorem nonflat (c : Cluster A D X E) (h : Straight A D) :
    Nonflat (enlarged D X E) := by
  obtain ⟨e,he⟩ := c.nonempty
  let center := A.site e false
  have hc : center ∈ X := c.ends _ he false
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp (c.degree _ hc)
  obtain ⟨mi,qi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,qj,ej⟩ := Finset.mem_filter.mp hj
  obtain ⟨mk,qk,ek⟩ := Finset.mem_filter.mp hk
  have vi := h.view (c.blocked _ mi).1 ei
  have vj := h.view (c.blocked _ mj).1 ej
  have vk := h.view (c.blocked _ mk).1 ek
  have si := vi.star (h.columns _ (c.blocked _ mi).1)
  have sj := vj.star (h.columns _ (c.blocked _ mj).1)
  have sk := vk.star (h.columns _ (c.blocked _ mk).1)
  have origin : D.pos center ∈ enlarged D X E := old hc
  have insideI := c.actual h mi qi
  have insideJ := c.actual h mj qj
  have insideK := c.actual h mk qk
  by_contra none
  have flat (v w : Point) (hv : v ∈ enlarged D X E) (hw : w ∈ enlarged D X E) :
      area (D.pos center) v w = 0 := by
    by_contra n
    exact none ⟨_,origin,_,hv,_,hw,n⟩
  exact si.noncollinear sj sk (vi.different vj ij) (vi.different vk ik) (vj.different vk jk)
    (flat _ _ insideI insideJ) (flat _ _ insideI insideK) (flat _ _ insideJ insideK)

theorem peak_origin (c : Cluster A D X E) (h : Straight A D)
    (hz : z ∈ enlarged D X E) (win : Peak (enlarged D X E) z) : z ∈ X.image D.pos := by
  rcases Finset.mem_union.mp hz with mem | added
  · exact mem
  obtain ⟨i,hi,inner⟩ := Finset.mem_biUnion.mp added
  have inside := List.mem_toFinset.mp inner
  obtain ⟨a,b⟩ := c.poles i hi (by intro emp; rw [emp] at inside; cases inside)
  have ok := h.columns i (c.blocked _ hi).1
  exact (Oriented.inside ok (c.endpoint h hi false) (c.endpoint h hi true)
    (Finset.mem_union_left _ a) (Finset.mem_union_left _ b)
    (fun _ hu => middle hi hu) inside win).elim

theorem peak_light (c : Cluster A D X E) (h : Straight A D) (hx : x ∈ X)
    (win : Peak (enlarged D X E) (D.pos x)) : x ∈ lightSites A D X E := by
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  by_contra! gt
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp gt
  obtain ⟨mi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,ej⟩ := Finset.mem_filter.mp hj
  have more : ¬ incident A E x ⊆ {i,j} := by
    intro sub
    exact not_le_of_gt (c.degree _ hx) ((Finset.card_le_card sub).trans Finset.card_le_two)
  obtain ⟨k,hk,miss⟩ := Finset.not_subset.mp more
  obtain ⟨mk,qk,ek⟩ := Finset.mem_filter.mp hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  have bi := c.blocked _ mi
  have bj := c.blocked _ mj
  have bk := c.blocked _ mk
  have vi := h.view bi.1 ei
  have vj := h.view bj.1 ej
  have vk := h.view bk.1 ek
  have si := vi.star (h.columns _ bi.1)
  have sj := vj.star (h.columns _ bj.1)
  have sk := vk.star (h.columns _ bk.1)
  obtain ⟨L,high⟩ := win
  exact si.light sj (h.large bi ei) (h.charge bi ei) (h.charge bj ej) (vi.different vj ij)
    sk.tip (vk.different vi miss.1) (vk.different vj miss.2) L
    (high _ (c.actual h mi _) si.side.different.1.symm)
    (high _ (c.actual h mj _) sj.side.different.1.symm)
    (high _ (c.actual h mk qk) sk.side.different.1.symm)

theorem three_light (c : Cluster A D X E) (h : Straight A D) :
    3 ≤ (lightSites A D X E).card := by
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr,a,b,d⟩ := (c.nonflat h).three
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (c.peak_origin h hp a)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (c.peak_origin h hq b)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (c.peak_origin h hr d)
  exact Finset.two_lt_card_iff.mpr
    ⟨i,j,k,c.peak_light h hi a,c.peak_light h hj b,c.peak_light h hk d,
      fun e => pq (congrArg D.pos e),fun e => pr (congrArg D.pos e),
      fun e => qr (congrArg D.pos e)⟩

end Cluster

#print axioms Straight.max_two
#print axioms Cluster.nonflat
#print axioms Cluster.peak_origin
#print axioms Cluster.peak_light
#print axioms Cluster.three_light
end PlaneCharge
