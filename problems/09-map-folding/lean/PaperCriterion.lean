import BooleanTwo

/-!
# The cyclic test as printed

The older one-tape parser opens a disk by inserting two auxiliary convex
corners. Neither is part of the tested cyclic word. Here the input is just
a bit string, and the four symbols 0, 1, 2, 3 are N, S, C, R respectively.
The cut k begins at R. The rest of the perimeter must read u R f.
-/
namespace Morgan.Packed
open Comb ThreeRows.Bounded.Bits ThreeRows.Rectangles
open ThreeRows.Bounded.Tableau

/-- Read consecutive symbols of the doubled perimeter starting at i.
The wrap occurs after 2n symbols. -/
def perimeter (w : Word) (i d : Nat) : List Nat :=
  (List.range d).map fun j => symbol w ((i+j)%(2*columns w))

def intervalTest (w : Word) : Prop :=
  0 < columns w ∧ w.size=3*columns w-2 ∧
  (∀ i, i+1<columns w → vertex w i=1) ∧
  ∃ k, k<2*columns w ∧ symbol w k=3 ∧ go w k=1 ∧
    ∃ u f, perimeter w (k+1) (2*columns w-1)=u++3::f ∧
        DiskWords.Parts false u ∧ DiskWords.Parts true f

theorem perimeter_eq (w : Word) (k : Nat) (a : k<2*columns w) :
    DiskWords.contour (layout (strip w) k)=
      2::2::perimeter w (k+1) (2*columns w-1) := by
  have z : k<(strip w).period := by rwa [strip_len]
  have size := whole_size (strip w) k
  rw [strip_len] at size
  unfold DiskWords.contour perimeter
  apply List.ext_getElem
  · simp only [List.length_cons,List.length_map,List.length_range]
    omega
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range]
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    simp only [List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    change token (strip w) (readAt (strip w).period k (j+2+1)) = _
    rw [at_mod z (by omega) (by rw [strip_len];omega),strip_len,
      show k+(j+2+1)-2=k+1+j by omega]
    exact (read_symbol w _ (by rw [strip_len];exact Nat.mod_lt _ (by omega))).symm

theorem two_cuts (w : Word) : intervalTest w ↔ cubicLanguage w := by
  constructor
  · rintro ⟨n,l,v,k,i,r,p,u,f,h,a,b⟩
    have j : k<(strip w).period := by rwa [strip_len]
    rw [read_symbol w k j] at r
    rw [directed] at p
    have s : direction (strip w) k=true := by
      cases d : direction (strip w) k <;> simp [d] at p ⊢
    exact ⟨l,v,k,⟨n,j,r,s⟩,u,f,a,b,by rw [perimeter_eq w k i,h]⟩
  rintro ⟨l,v,k,g,u,f,a,b,h⟩
  have i := g.index
  rw [strip_len] at i
  rw [perimeter_eq w k i] at h
  exact ⟨g.pos,l,v,k,i,(read_symbol w k g.index).trans g.reflex,
    by rw [directed,g.starts];rfl,u,f,(List.cons.inj (List.cons.inj h).2).2,a,b⟩

theorem interval_correct (w : Word) : intervalTest w ↔ atHeight 2 w :=
  (two_cuts w).trans (cubic_correct w)

theorem interval_time : Deterministic intervalTest := by
  rw [show intervalTest=cubicLanguage from funext fun w => propext (two_cuts w)]
  exact polynomial_interval

#print axioms interval_correct
#print axioms interval_time
end Morgan.Packed
