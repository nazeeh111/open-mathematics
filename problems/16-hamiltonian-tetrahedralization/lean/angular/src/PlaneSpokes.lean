import PlaneFan
import PlaneExtreme

/-!
# Free spokes and the four-sector alternative

In a full fan with at least four rays, a free spoke exists unless
one of the pairs of neighboring tips has the center on its open
segment. At five or more rays the exception is unnecessary.
-/

noncomputable section
open scoped Classical
namespace PlaneCharge

variable {N : Finset Point} {x y z : Point} {s t u : Spoke}

theorem adjacent_triple (h : Star x N s) (g : Star x N t) (f : Star x N u)
    (four : 4 ≤ N.card)
    (hs : 5 ≤ N.card ∨ x ∉ openSegment ℝ s.left s.right)
    (ht : 5 ≤ N.card ∨ x ∉ openSegment ℝ t.left t.right)
    (a : Charged x s) (b : Charged x t) (c : Charged x u)
    (st : s.tip ≠ t.tip) (su : s.tip ≠ u.tip) (tu : t.tip ≠ u.tip) : False := by
  have missing : ¬ N ⊆ {s.tip,t.tip,u.tip} := by
    intro sub
    have small := (Finset.card_le_card sub).trans Finset.card_le_three
    omega
  obtain ⟨q,hq,miss⟩ := Finset.not_subset.mp missing
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  obtain ⟨qs,qt,qu⟩ := miss
  have adj := g.adjacent_or_aligned f ht b c tu
  rcases h.adjacent_or_aligned g hs a b st with ⟨l,l'⟩ | ⟨r,r'⟩ <;>
    rcases h.adjacent_or_aligned f hs a c su with ⟨d,d'⟩ | ⟨e,e'⟩
  · exact tu (l.symm.trans d)
  · rcases adj with ⟨p,_⟩ | ⟨p,_⟩
    · have small := (g.strict b hq qt (p.symm ▸ qu) (l'.symm ▸ qs)).2
      have large := (f.weak c hq qu).1
      rw [l'] at small
      rw [e'] at large
      exact not_lt_of_ge large small
    exact su (l'.symm.trans p)
  · rcases adj with ⟨p,_⟩ | ⟨p,_⟩
    · exact su (r'.symm.trans p)
    have large := (g.strict b hq qt (r'.symm ▸ qs) (p.symm ▸ qu)).1
    have small := (f.weak c hq qu).2
    rw [r'] at large
    rw [d'] at small
    exact not_lt_of_ge small large
  exact tu (r.symm.trans e)

theorem Star.charge_at_neighbor (h : Star x N s)
    (win : Peak (Insert.insert x N) s.tip)
    (bad : ¬ Cross x s.tip s.left s.right) : Charged x s := by
  rcases h.side.blocked bad with pay | wrong
  · exact pay
  obtain ⟨L,high⟩ := win
  have ne := h.side.different
  exact (h.side.reverse.no_peak wrong L (high _ (Finset.mem_insert_self _ _) ne.1)
    (high _ (Finset.mem_insert_of_mem h.right) ne.2.2.2.2.1.symm)
    (high _ (Finset.mem_insert_of_mem h.left) ne.2.2.2.1.symm)).elim

theorem Star.no_peak_here (h : Star x N s) (pay : Charged x s) :
    ¬ Peak (insert x N) x := by
  rintro ⟨L,high⟩
  obtain ⟨xt,xl,xr,_⟩ := h.side.different
  exact h.side.no_peak pay L (high _ (Finset.mem_insert_of_mem h.tip) xt.symm)
    (high _ (Finset.mem_insert_of_mem h.left) xl.symm)
    (high _ (Finset.mem_insert_of_mem h.right) xr.symm)

/-- The family P allows an application to require incidence labels
and surface triangles in the witness, in addition to its geometry. -/
theorem free_spoke (P : Spoke → Prop) (four : 4 ≤ N.card)
    (all : ∀ y ∈ N, ∃ s : Spoke, s.tip = y ∧ Star x N s ∧ P s)
    (ok : ∀ s, Star x N s → P s → 5 ≤ N.card ∨ x ∉ openSegment ℝ s.left s.right) :
    ∃ s, Star x N s ∧ P s ∧ Cross x s.tip s.left s.right := by
  by_contra none
  have present := Finset.card_pos.mp (show 0 < N.card by omega)
  obtain ⟨v,hv⟩ := present
  obtain ⟨w,_,hw,_⟩ := all _ hv
  have full : Nonflat (insert x N) :=
    ⟨x,Finset.mem_insert_self _ _,_,Finset.mem_insert_of_mem hw.tip,
      _,Finset.mem_insert_of_mem hw.left,hw.side.left.ne'⟩
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk,pi,pj,pk⟩ := full.three
  have pay (y : Point) (inN : y ∈ N) (win : Peak (insert x N) y) :
      ∃ s, s.tip = y ∧ Star x N s ∧ P s ∧ Charged x s := by
    obtain ⟨s,eq,a,b⟩ := all y inN
    exact ⟨s,eq,a,b,a.charge_at_neighbor (eq.symm ▸ win) (fun good => none ⟨s,a,b,good⟩)⟩
  have center : ¬ Peak (insert x N) x := by
    intro win
    rcases Finset.mem_insert.mp hi with e|mem
    · have mem := (Finset.mem_insert.mp hj).resolve_left (fun h => ij (e.trans h.symm))
      obtain ⟨_,_,g,_,paid⟩ := pay _ mem pj
      exact g.no_peak_here paid win
    obtain ⟨_,_,g,_,paid⟩ := pay _ mem pi
    exact g.no_peak_here paid win
  have good (y : Point) (mem : y ∈ insert x N) (win : Peak (insert x N) y) : y ∈ N :=
    (Finset.mem_insert.mp mem).resolve_left (fun eq => center (eq ▸ win))
  obtain ⟨s,si,u,up,a⟩ := pay _ (good _ hi pi) pi
  obtain ⟨t,tj,v',vp,b⟩ := pay _ (good _ hj pj) pj
  obtain ⟨r,rk,w',_,c⟩ := pay _ (good _ hk pk) pk
  exact adjacent_triple u v' w' four (ok _ u up) (ok _ v' vp) a b c
    (by rw [si,tj]; exact ij) (by rw [si,rk]; exact ik) (by rw [tj,rk]; exact jk)

#print axioms adjacent_triple
#print axioms free_spoke
end PlaneCharge
