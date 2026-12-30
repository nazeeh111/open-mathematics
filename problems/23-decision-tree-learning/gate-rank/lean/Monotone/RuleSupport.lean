import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-!
An activation compares every setting of a data block with a fixed function.
At an inclusion-maximal data support, its value is fixed by the address
alone. No monotonicity hypothesis is required for this part.
-/

namespace CubeTree.Rule
open Finset

variable {I : Type} [DecidableEq I]

abbrev Word (I : Type) := I → Bool

def Agree (s : Finset I) (x y : Word I) :=
  ∀ i ∈ s, x i = y i

def Edge (i : I) (x y : Word I) :=
  ∀ j, j ≠ i → x j = y j

def Live (g : Word I → Prop) (i : I) :=
  ∃ u v, Edge i u v ∧ g u ∧ ¬ g v

def write (D : Finset I) (x u : Word I) : Word I :=
  fun i => if i ∈ D then u i else x i

def Matches (f g : Word I → Prop) (D : Finset I) (x : Word I) :=
  ∀ z, f (write D x z) ↔ g z

theorem outside {J D : Finset I} (hj : Disjoint J D) (x u : Word I) :
    Agree J (write D x u) x := by
  intro i hi
  simp [write, disjoint_left.mp hj hi]

/-- Relevance of the equality test supplies an actual changing edge of f. -/
theorem inherited {f g : Word I → Prop} {D : Finset I} {i : I}
    (h : Live (Matches f g D) i) :
    Live f i ∧ i ∉ D := by
  obtain ⟨x,y,xy,yes,no⟩ := h
  unfold Matches at no
  obtain ⟨z,hz⟩ := not_forall.mp no
  have same : Edge i (write D x z) (write D y z) := by
    intro j ne
    simp [write, xy j ne]
  have off : i ∉ D := by
    intro hi
    have eq : write D x z = write D y z := by
      funext j
      by_cases q : j = i
      · simp [q,write,hi]
      exact same j q
    exact hz (eq ▸ yes z)
  refine ⟨?_,off⟩
  by_cases label : g z
  · exact ⟨_,_,same,(yes z).mpr label,fun h => hz (iff_of_true h label)⟩
  · have hy : f (write D y z) := by
      by_contra h
      exact hz (iff_of_false h label)
    exact ⟨write D y z,write D x z,fun j nj => (same j nj).symm,
      hy,fun h => label ((yes z).mp h)⟩

/-- A visible edge on a face must be among the active data at that address. -/
theorem subset {f g : Word I → Prop} {J D : Finset I}
    (S : Word I → Finset I) (off : Disjoint J D)
    (live : ∀ i ∈ D, Live g i)
    (rule : ∀ x u v, Agree J u x → Agree J v x → Agree (S x) u v → (f u ↔ f v))
    {x : Word I} (hit : Matches f g D x) :
    D ⊆ S x := by
  intro i hi
  obtain ⟨u,v,edge,yes,no⟩ := live i hi
  by_contra skip
  have h : Agree (S x) (write D x u) (write D x v) := by
    intro j hj
    have ne : j ≠ i := fun eq => skip (eq ▸ hj)
    simp [write, edge j ne]
  exact no ((hit v).mp ((rule x _ _ (outside off x u) (outside off x v) h).mp
    ((hit u).mpr yes)))

theorem transfer {f g : Word I → Prop} {J D : Finset I}
    (S : Word I → Finset I) (off : Disjoint J D)
    (live : ∀ i ∈ D, Live g i)
    (rule : ∀ x u v, Agree J u x → Agree J v x → Agree (S x) u v → (f u ↔ f v))
    (maximal : ∀ x, D ⊆ S x → S x = D)
    {x y : Word I} (same : Agree J x y) (hit : Matches f g D x) :
    Matches f g D y := by
  have eq := maximal x (subset S off live rule hit)
  intro z
  have addr : Agree J (write D y z) x :=
    fun i hi => (outside off y z i hi).trans (same i hi).symm
  have data : Agree (S x) (write D y z) (write D x z) := by
    rw [eq]
    intro i hi
    simp [write, hi]
  exact (rule x _ _ addr (outside off x z) data).trans (hit z)

/-- The discovered support lies inside any witnessing controls for which
D is inclusion-maximal among active data sets. -/
theorem controller {f g : Word I → Prop} {J D : Finset I}
    (S : Word I → Finset I) (off : Disjoint J D)
    (live : ∀ i ∈ D, Live g i)
    (rule : ∀ x u v, Agree J u x → Agree J v x → Agree (S x) u v → (f u ↔ f v))
    (maximal : ∀ x, D ⊆ S x → S x = D)
    {i : I} (change : Live (Matches f g D) i) :
    i ∈ J := by
  obtain ⟨x,y,e,yes,no⟩ := change
  by_contra h
  have a : Agree J x y := fun j hj => e j (fun eq => h (eq ▸ hj))
  exact no (transfer S off live rule maximal a yes)

end CubeTree.Rule
