import PlaneCluster

/-!
# The count with the three rim edges restored

No minimum induced degree is assumed. Delete an off-rim site of degree
at most two when possible. Otherwise count the exposed points and the
rim losses independently, including sites that are both exposed and on
the rim. This applies to any subset with at least two old sites.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

def rimSites (A : Layout) (X : Finset Nat) := X.filter (fun x => A.rim x = true)

structure Plain (A : Layout) (D : Scene) (X E : Finset Nat) : Prop where
  blocked : ∀ i ∈ E, Denied A D i
  ends : ∀ i ∈ E, ∀ q, A.site i q ∈ X
  one : ∀ i ∈ E, (D.chain i).inner = []

variable {A : Layout} {D : Scene} {X E : Finset Nat} {i j x : Nat}

theorem Straight.rim_empty (h : Straight A D)
    (blocked : ∀ i ∈ E, Denied A D i) (on : A.rim x = true) :
    received A D E x = ∅ := by
  ext i
  simp only [received,Finset.mem_filter,show i ∈ (∅ : Finset Nat) ↔ False by simp,iff_false]
  rintro ⟨hi,e⟩
  have zero := h.interior (blocked i hi)
  rw [e,on] at zero
  cases zero

theorem Straight.count (h : Straight A D)
    (blocked : ∀ i ∈ E, Denied A D i) (ends : ∀ i ∈ E, ∀ q, A.site i q ∈ X) :
    E.card + (lightSites A D X E).card + (rimSites A X).card ≤ 2 * X.card := by
  have inside : ∀ i ∈ E, SiteOf A D i ∈ X := fun j hj => ends j hj _
  have sum : ∑ x ∈ X, (received A D E x).card = E.card := by
    simpa [received] using (Finset.sum_fiberwise_of_maps_to inside (fun _ => (1:ℕ)))
  rw [← sum,lightSites,rimSites,Finset.card_filter,Finset.card_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have total : 2 * X.card = ∑ _x ∈ X, (2:ℕ) := by simp [Nat.mul_comm]
  rw [total]
  apply Finset.sum_le_sum
  intro v _
  by_cases on : A.rim v = true
  · simp [h.rim_empty blocked on,on]
  · have cap := h.max_two blocked v
    rw [if_neg on]
    split <;> omega

namespace Plain

theorem tip (f : Plain A D X E) (h : Straight A D) (hi : i ∈ E) (q : Bool) :
    (D.ray i q).tip = D.pos (A.site i (!q)) := by
  have e := (h.views i (f.blocked _ hi).1 (!q)).origin
  rw [← e]
  cases q <;> simp [Scene.ray,Strip.spoke,Strip.endAt,f.one _ hi]

theorem actual (f : Plain A D X E) (h : Straight A D) (hi : i ∈ E) (q : Bool) :
    (D.ray i q).tip ∈ X.image D.pos := by
  rw [f.tip h hi q]
  exact Finset.mem_image_of_mem _ (f.ends i hi _)

theorem distinct (f : Plain A D X E) (h : Straight A D) (hi : i ∈ E) :
    A.site i false ≠ A.site i true := by
  have v := h.views _ (f.blocked _ hi).1 false
  have ne := (v.star (h.columns _ (f.blocked _ hi).1)).side.different.1
  rw [f.tip h hi] at ne
  exact fun eq => ne (congrArg D.pos eq)

theorem pair (f : Plain A D X E) (h : Straight A D)
    (hx : X.card = 2) :
    E.card + (rimSites A X).card.choose 2 + 3 ≤ 2 * X.card := by
  obtain ⟨x,y,xy,e⟩ := Finset.card_eq_two.mp hx
  have order (i) (hi : i ∈ E) : ∃ q, A.site i q = x ∧ A.site i (!q) = y := by
    have s := f.ends i hi false
    have t := f.ends i hi true
    rw [e] at s t
    simp only [Finset.mem_insert,Finset.mem_singleton] at s t
    rcases s with sx|sy <;> rcases t with tx|ty
    · exact (f.distinct h hi (sx.trans tx.symm)).elim
    · exact ⟨false,sx,ty⟩
    · exact ⟨true,tx,sy⟩
    · exact (f.distinct h hi (sy.trans ty.symm)).elim
  have cap : E.card ≤ 1 := by
    by_contra! two
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp two
    obtain ⟨q,iq,qi⟩ := order _ hi
    obtain ⟨r,jr,rj⟩ := order _ hj
    apply (h.view (f.blocked _ hi).1 iq).different (h.view (f.blocked _ hj).1 jr) ne
    rw [f.tip h hi,f.tip h hj,qi,rj]
  have rimBound := Finset.card_le_card (show rimSites A X ⊆ X from Finset.filter_subset _ _)
  by_cases some : E.Nonempty
  · obtain ⟨i,hi⟩ := some
    have less : (rimSites A X).card < X.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro sub
      have on := (Finset.mem_filter.mp (show SiteOf A D i ∈ rimSites A X from sub (f.ends i hi _))).2
      rw [h.interior (f.blocked _ hi)] at on
      cases on
    rw [Nat.choose_eq_zero_of_lt (show (rimSites A X).card < 2 by omega)]
    omega
  · have no : E.card = 0 := Nat.eq_zero_of_not_pos (fun ht => some (Finset.card_pos.mp ht))
    have bound : (rimSites A X).card.choose 2 ≤ 1 := by
      have e' : (rimSites A X).card = 0 ∨ (rimSites A X).card = 1 ∨
          (rimSites A X).card = 2 := by omega
      rcases e' with u|u|u <;> rw [u] <;> decide
    omega

/-- A single off-rim site of induced degree three already rules out
collinearity of the whole chosen set. -/
theorem nonflat (f : Plain A D X E) (h : Straight A D)
    (hx : x ∈ X) (high : 2 < (incident A E x).card) : Nonflat (X.image D.pos) := by
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp high
  obtain ⟨mi,qi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,qj,ej⟩ := Finset.mem_filter.mp hj
  obtain ⟨mk,qk,ek⟩ := Finset.mem_filter.mp hk
  have vi := h.view (f.blocked _ mi).1 ei
  have vj := h.view (f.blocked _ mj).1 ej
  have vk := h.view (f.blocked _ mk).1 ek
  have si := vi.star (h.columns _ (f.blocked _ mi).1)
  have sj := vj.star (h.columns _ (f.blocked _ mj).1)
  have sk := vk.star (h.columns _ (f.blocked _ mk).1)
  by_contra none
  have flat (v w : Point) (hv : v ∈ X.image D.pos) (hw : w ∈ X.image D.pos) :
      area (D.pos x) v w = 0 := by
    by_contra n
    exact none ⟨_,Finset.mem_image_of_mem _ hx,_,hv,_,hw,n⟩
  exact si.noncollinear sj sk (vi.different vj ij) (vi.different vk ik) (vj.different vk jk)
    (flat _ _ (f.actual h mi qi) (f.actual h mj qj))
    (flat _ _ (f.actual h mi qi) (f.actual h mk qk))
    (flat _ _ (f.actual h mj qj) (f.actual h mk qk))

theorem peak (f : Plain A D X E) (h : Straight A D) (hx : x ∈ X)
    (high : A.rim x = false → 2 < (incident A E x).card)
    (win : Peak (X.image D.pos) (D.pos x)) : x ∈ lightSites A D X E := by
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  by_contra! gt
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp gt
  obtain ⟨mi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨mj,ej⟩ := Finset.mem_filter.mp hj
  have bi := f.blocked _ mi
  have bj := f.blocked _ mj
  have more : ¬ incident A E x ⊆ {i,j} := by
    intro sub
    exact not_le_of_gt (high (ei ▸ h.interior bi)) ((Finset.card_le_card sub).trans Finset.card_le_two)
  obtain ⟨k,hk,miss⟩ := Finset.not_subset.mp more
  obtain ⟨mk,qk,ek⟩ := Finset.mem_filter.mp hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  have bk := f.blocked _ mk
  have vi := h.view bi.1 ei
  have vj := h.view bj.1 ej
  have vk := h.view bk.1 ek
  have si := vi.star (h.columns _ bi.1)
  have sj := vj.star (h.columns _ bj.1)
  have sk := vk.star (h.columns _ bk.1)
  obtain ⟨L,top⟩ := win
  exact si.light sj (h.large bi ei) (h.charge bi ei) (h.charge bj ej) (vi.different vj ij)
    sk.tip (vk.different vi miss.1) (vk.different vj miss.2) L
    (top _ (f.actual h mi _) si.side.different.1.symm)
    (top _ (f.actual h mj _) sj.side.different.1.symm)
    (top _ (f.actual h mk qk) sk.side.different.1.symm)

theorem erase (f : Plain A D X E) (x : Nat) :
    Plain A D (X.erase x) (E \ incident A E x) := by
  refine ⟨fun i hi => f.blocked _ (Finset.mem_sdiff.mp hi).1,?_,
    fun i hi => f.one _ (Finset.mem_sdiff.mp hi).1⟩
  intro i hi q
  obtain ⟨here,out⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_erase.mpr ⟨fun e => out (Finset.mem_filter.mpr ⟨here,q,e⟩),f.ends i here q⟩

theorem count (f : Plain A D X E) (h : Straight A D)
    (size : 2 ≤ X.card) (rim : (rimSites A X).card ≤ 3) :
    E.card + (rimSites A X).card.choose 2 + 3 ≤ 2 * X.card := by
  induction X using Finset.strongInductionOn generalizing E with
  | _ X ih =>
    by_cases tiny : X.card = 2
    · exact f.pair h tiny
    by_cases low : ∃ x ∈ X, A.rim x = false ∧ (incident A E x).card ≤ 2
    · obtain ⟨v,hv,off,small⟩ := low
      have same : rimSites A (X.erase v) = rimSites A X := by
        ext i
        simp only [rimSites,Finset.mem_filter,Finset.mem_erase]
        exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨fun eq => by subst i; rw [off] at e; simp at e,e.1⟩,e.2⟩⟩
      have n := Finset.card_erase_of_mem hv
      have step := ih (X.erase v) (Finset.erase_ssubset hv) (f.erase v)
        (by omega) (by rwa [same])
      rw [same] at step
      have budget := Finset.card_sdiff_add_card_eq_card
        (show incident A E v ⊆ E from Finset.filter_subset _ _)
      omega
    have high (x) (hx : x ∈ X) (off : A.rim x = false) : 2 < (incident A E x).card :=
      lt_of_not_ge (fun small => low ⟨x,hx,off,small⟩)
    have credit : (rimSites A X).card.choose 2 ≤ (rimSites A X).card := by
      have adj : (rimSites A X).card = 0 ∨ (rimSites A X).card = 1 ∨
          (rimSites A X).card = 2 ∨ (rimSites A X).card = 3 := by omega
      rcases adj with t|t|t|t <;> rw [t] <;> decide
    by_cases present : E.Nonempty
    · obtain ⟨i,hi⟩ := present
      have member : SiteOf A D i ∈ X := f.ends i hi _
      have tri := f.nonflat h member (high _ member (h.interior (f.blocked i hi)))
      obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr,a,b,d⟩ := tri.three
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
      have short : 2 < (lightSites A D X E).card := Finset.two_lt_card_iff.mpr
        ⟨v,w,z,f.peak h hv (high _ hv) a,f.peak h hw (high _ hw) b,f.peak h hz (high _ hz) d,
          fun e => pq (congrArg D.pos e),fun e => pr (congrArg D.pos e),fun e => qr (congrArg D.pos e)⟩
      have bound := h.count f.blocked f.ends
      omega
    · have empty : E.card = 0 := Nat.eq_zero_of_not_pos (fun ht => present (Finset.card_pos.mp ht))
      omega

end Plain

theorem crowded (h : Straight A D) (size : 2 ≤ X.card) (rim : (rimSites A X).card ≤ 3)
    (eligible : ∀ i ∈ E, A.eligible i = true)
    (ends : ∀ i ∈ E, ∀ q, A.site i q ∈ X) (plain : ∀ i ∈ E, (D.chain i).inner = [])
    (excess : 2 * X.card < E.card + (rimSites A X).card.choose 2 + 3) :
    ∃ i ∈ E, Offered A D i := by
  by_contra no
  have all : Plain A D X E :=
    ⟨fun i hi => ⟨eligible i hi,fun offer => no ⟨i,hi,offer⟩⟩,ends,plain⟩
  exact (not_le_of_gt excess) (all.count h size rim)

#print axioms Straight.count
#print axioms Plain.count
#print axioms crowded
end PlaneCharge
