import MarkedFlipBlocksCheck
import MarkedFlipRegion

/-!
An explicit allocation for the closed triangular-opening input. Its
output is precisely the six named tetrahedra in the original example.
The block on the last visit is a strict replacement across cy.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry.MarkedFlip.Check.Triangular
open FiveSite

abbrev W := insert p (vertices P)
abbrev hosts := HostCells p tour
abbrev omittedCells := MissedCells p data.triangles tour
abbrev entry := inMark p tour
abbrev leave := outMark p tour
abbrev Miss := Fin (omitted data.triangles tour).card

def hostFor (_ : Miss) : Fin 4 := 3

private theorem marked : MarkedPath p W hosts omittedCells entry leave {p,a,c} {p,b,c} :=
  (cycle.inputs stacked rank front triangulation incidence incoming outgoing).1

private theorem initial : ConeMesh p W (oldCells hosts omittedCells) :=
  (cycle.inputs stacked rank front triangulation incidence incoming outgoing).2.1

private theorem retain (i : Fin 4) : Retained p (hosts i) (entry i) (leave i) := by
  obtain ⟨four,_,full,apex⟩ := initial.tetra _ (host_mem hosts omittedCells i)
  exact ⟨four,full,apex,⟨(marked.entry i).three,(marked.entry i).sub⟩,
    ⟨(marked.exit i).three,(marked.exit i).sub⟩⟩

def singletonBlock (i : Fin 4) : Piece p := .keep _ _ _ (retain i)
def changedBlock : Piece p := .pair localP rfl 3 _ change
def blocks : Fin 4 → Piece p := ![singletonBlock 0,singletonBlock 1,singletonBlock 2,changedBlock]

private theorem missed (j : Miss) : enumerateOmissions data.triangles tour j = data.face 5 := by
  have h : enumerateOmissions data.triangles tour j ∈ omitted data.triangles tour :=
    ((omitted data.triangles tour).equivFin.symm j).property
  rwa [omitted_face,Finset.mem_singleton] at h

theorem cross_at_host (j : Miss) :
    CrossIn (Stacked.project p data.rows 0) (visits tour (hostFor j))
      (enumerateOmissions data.triangles tour j) := by
  rw [missed]
  exact free_side

private theorem old_pair_eq : original localP 0 = hosts 3 ∧
    ∀ j : Miss, original localP 1 = omittedCells j := by
  have h4 : data.face 4 = {c,y,b} := by
    rw [FacetRows.face,labels]
    change ({1,2,3} : Finset Site).image P = _
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  have h5 : data.face 5 = {c,y,x} := by
    rw [FacetRows.face,labels]
    change ({1,2,4} : Finset Site).image P = _
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  constructor
  · change ({p,y,c,b} : Finset Space) = insert p (data.face 4)
    rw [h4,Finset.insert_comm y c]
  · intro j
    change ({p,y,c,x} : Finset Space) = insert p (enumerateOmissions data.triangles tour j)
    rw [missed j,h5,Finset.insert_comm y c]

private theorem enter3 : changedBlock.enter = entry 3 := by
  have h : cycleEdge tour 3 = {y,b} := by
    rw [tour,data.edge_labels visit,labels,labels,
      show label (visit (3 : Fin 5).castSucc) ∩ label (visit (3 : Fin 5).succ) = {2,3} by decide]
    rw [Finset.image_insert,Finset.image_singleton]
    rfl
  change ({p,y,b} : Finset Space) = insert p (cycleEdge tour 3)
  rw [h]

private theorem leave3 : changedBlock.leave = leave 3 := by
  change ({p,c,b} : Finset Space) = insert p (cycleEdge tour (Fin.last 4))
  rw [outgoing,Finset.pair_comm c b]

private theorem one : (omitted data.triangles tour).card = 1 := by
  rw [omitted_face,Finset.card_singleton]

private def onlyMiss : Miss := ⟨0,by rw [one]; decide⟩

private theorem injective_host : Function.Injective hostFor := by
  intro i j _
  have h := one
  exact Fin.ext (by omega)

theorem exact_allocation : Allocation hosts omittedCells entry leave hostFor blocks := by
  have assigned (i : Fin 4) : (∃ j, hostFor j = i) ↔ 3 = i :=
    ⟨fun ⟨_,e⟩ => e,fun e => ⟨onlyMiss,e⟩⟩
  have old_right (i : Fin 4) (X : Finset Space) :
      (∃ j, hostFor j = i ∧ X = omittedCells j) ↔ 3 = i ∧ X = original localP 1 := by
    constructor
    · rintro ⟨j,e,h⟩
      exact ⟨e,h.trans (old_pair_eq.2 j).symm⟩
    · rintro ⟨e,h⟩
      exact ⟨onlyMiss,e,h.trans (old_pair_eq.2 _)⟩
  constructor
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact enter3
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact leave3
  · intro i X
    rw [old_right]
    by_cases e : i = 3
    · subst i
      change (∃ j, original localP j = X) ↔ X = hosts 3 ∨ 3 = (3:Fin 4) ∧ X = original localP 1
      rw [Fin.exists_fin_two,old_pair_eq.1,and_iff_right rfl]
      exact or_congr eq_comm eq_comm
    · rw [or_iff_left (show ¬ (3 = i ∧ X = original localP 1) from fun h => e h.1.symm)]
      fin_cases i
      · exact eq_comm
      · exact eq_comm
      · exact eq_comm
      · exact (e rfl).elim
  · intro i
    simp only [assigned]
    fin_cases i <;> rfl

theorem explicit_size : Size blocks = 6 := by
  unfold Size
  simp [Fin.sum_univ_succ,lengths,blocks,changedBlock,singletonBlock,Piece.size]

/-- Only the fourth host changes. All three preceding blocks have
length one, so the starting position equals the host number. -/
private theorem position (i : Fin 4) (j : Fin (blocks i).size) :
    (Fin.cast explicit_size (slot blocks i j)).val = i.val + j.val := by
  change (slot blocks i j).val = i.val + j.val
  rw [slot_val]
  have earlier (h : Fin 4) (lt : h < i) : (blocks h).size = 1 := by
    fin_cases h
    · rfl
    · rfl
    · rfl
    · exact ((show ∀ k : Fin 4, ¬ 3 < k by decide) i lt).elim
  have count : ∀ i : Fin 4, (Finset.univ.filter (fun h => h < i)).card = i.val := by decide
  have eq : (∑ h ∈ Finset.univ.filter (fun h => h < i), (blocks h).size) =
      ∑ _h ∈ Finset.univ.filter (fun h => h < i), 1 := by
    exact Finset.sum_congr rfl (fun h hmem => earlier h (Finset.mem_filter.mp hmem).2)
  rw [eq]
  simp [count]

private theorem kept_early (i : Fin 3) :
    chain ⟨i.val,by omega⟩ = hosts i.castSucc := by
  let emb : Site → Fin 6 := Fin.castSucc
  have table : ∀ i : Fin 3, newLabels ⟨i.val,by omega⟩ =
      insert 5 ((label (visit i.castSucc.castSucc.succ)).image emb) := by decide
  have e : site ∘ emb = P := by
    funext h
    fin_cases h <;> rfl
  rw [chain,table,Finset.image_insert,Finset.image_image,e]
  change _ = insert p (data.face (visit i.castSucc.castSucc.succ))
  rw [FacetRows.face,labels]
  rfl

private theorem three_last (i : Fin 3) :
    chain ⟨3+i.val,by omega⟩ = around localP i := by
  fin_cases i
  · change ({5,2,3,4} : Finset (Fin 6)).image site = _
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  · change ({2,1,3,4} : Finset (Fin 6)).image site = _
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl
  · change ({5,1,3,4} : Finset (Fin 6)).image site = _
    simp only [Finset.image_insert,Finset.image_singleton]
    rfl

theorem same_chain (i : Fin (Size blocks)) :
    flatten blocks i = chain (Fin.cast explicit_size i) := by
  obtain ⟨b,j,rfl⟩ := slot_surjective blocks i
  rw [flatten_eval]
  fin_cases b
  · change Fin 1 at j
    fin_cases j
    have e : Fin.cast explicit_size (slot blocks 0 ⟨0,by decide⟩) = 0 :=
      Fin.ext (position 0 _)
    exact (kept_early 0).symm.trans (congrArg chain e.symm)
  · change Fin 1 at j
    fin_cases j
    have e : Fin.cast explicit_size (slot blocks 1 ⟨0,by decide⟩) = 1 :=
      Fin.ext (position 1 _)
    exact (kept_early 1).symm.trans (congrArg chain e.symm)
  · change Fin 1 at j
    fin_cases j
    have e : Fin.cast explicit_size (slot blocks 2 ⟨0,by decide⟩) = 2 :=
      Fin.ext (position 2 _)
    exact (kept_early 2).symm.trans (congrArg chain e.symm)
  · change Fin 3 at j
    have e : Fin.cast explicit_size (slot blocks 3 j) = ⟨3+j.val,by omega⟩ :=
      Fin.ext (position 3 j)
    exact (three_last j).symm.trans (congrArg chain e.symm)

/-- All conclusions of the stronger certificate hold for the explicit
order pacx, paxy, paby, pybx, ycbx, pcbx, with its actual host map. -/
theorem assembled_chain :
    Assembly W hosts omittedCells entry leave {p,a,c} {p,b,c} hostFor blocks
      (fun i => chain (Fin.cast explicit_size i)) := by
  rw [← (funext same_chain)]
  exact exact_allocation.assemble marked initial injective_host

#print axioms cross_at_host
#print axioms exact_allocation
#print axioms same_chain
#print axioms assembled_chain

end PolytopeGeometry.MarkedFlip.Check.Triangular
