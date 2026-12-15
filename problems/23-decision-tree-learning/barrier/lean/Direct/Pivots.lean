import Direct.Graphs

/-!
Coordinate refinement on the ordinary binary cube. A nonempty affine
cell is described by closure under x + y + z, with pointwise addition
modulo two. The old pivots are preserved when observing further bits.
-/

open Finset UniformBarrier
open scoped Classical
noncomputable section
namespace Direct.Pivots
open Graphs

set_option maxHeartbeats 1400000

variable {I : Type}
variable {C : Finset (Input I)} {S : Finset I} {x : Input I}

def move (a b c : Input I) : Input I :=
  fun i => (a i ^^ b i) ^^ c i

def Affine (C : Finset (Input I)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, move a b c ∈ C

def slice (C : Finset (Input I)) (T : Finset I) (x : Input I) : Finset (Input I) :=
  C.filter fun y => Agrees T y x

theorem slice_iff {T : Finset I} {y : Input I} :
    y ∈ slice C T x ↔ y ∈ C ∧ ∀ i ∈ T, y i = x i :=
  mem_filter

theorem slice_affine {T : Finset I} (h : Affine C) : Affine (slice C T x) := by
  intro a ha b hb c hc
  obtain ⟨ma,ea⟩ := slice_iff.mp ha
  obtain ⟨mb,eb⟩ := slice_iff.mp hb
  obtain ⟨mc,ec⟩ := slice_iff.mp hc
  refine slice_iff.mpr ⟨h a ma b mb c mc,fun i hi => ?_⟩
  unfold move
  rw [ea _ hi,eb _ hi,ec _ hi]
  cases x i <;> rfl

private theorem unique (g : Graph C S) {y z : Input I} (a : y ∈ C) (b : z ∈ C)
    (e : ∀ i ∉ S, y i = z i) : y = z :=
  (g z).unique ⟨a,e⟩ ⟨b,fun _ _ => rfl⟩

variable [Fintype I] [DecidableEq I]

/-- A nonconstant coordinate on a graph changes on an edge of the
free cube, regardless of how the determined coordinates were chosen. -/
theorem edge (g : Graph C S) (hx : x ∈ C) (i : I) (nc : ¬ ∀ y ∈ C, y i = x i) :
    ∃ j ∉ S, ∃ a ∈ C, ∃ b ∈ C, a i ≠ b i ∧ a j ≠ b j ∧
      ∀ k ∉ S, k ≠ j → a k = b k := by
  by_contra bad
  have fixed : ∀ T : Finset I, ∀ y ∈ C, (∀ k ∉ S, k ∉ T → y k = x k) → y i = x i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro y hy e
      exact congrFun (unique g hy hx (fun k hk => e k hk (by simp))) i
    | @insert j T _ ih =>
      intro y hy e
      by_cases inside : j ∈ S
      · apply ih y hy
        intro k hk kt
        exact e k hk (by simp [kt,show k ≠ j from fun h => hk (h.symm ▸ inside)])
      let w := fun k => if k = j then x k else y k
      obtain ⟨z,hz,agree⟩ := (g w).exists
      have other : ∀ k ∉ S, k ≠ j → y k = z k := by
        intro k hk h
        exact ((agree k hk).trans (if_neg h)).symm
      have smaller : z i = x i := by
        apply ih z hz
        intro k hk kt
        by_cases same : k = j
        · subst k
          simpa [w] using agree j inside
        rw [← other k hk same]
        exact e k hk (by simp [same,kt])
      by_cases same : y i = z i
      · exact same.trans smaller
      have differ : y j ≠ z j := by
        intro eq
        apply same
        apply congrFun _ i
        apply unique g hy hz
        intro k hk
        by_cases he : k = j
        · exact he.symm ▸ eq
        exact other k hk he
      exact False.elim (bad ⟨j,inside,y,hy,z,hz,same,differ,other⟩)
  exact nc (fun y hy => fixed univ y hy (by simp))

private theorem stays {u v w : Bool} (h : u = v) : ((u ^^ v) ^^ w) = w := by
  subst v
  cases u <;> cases w <;> rfl

private theorem flips {u v w l : Bool} (h : u ≠ v) (e : w ≠ l) :
    ((u ^^ v) ^^ w) = l := by
  cases u <;> cases v <;> cases w <;> cases l <;> simp_all

theorem expose (g : Graph C S) (aff : Affine C) (hx : x ∈ C) (i : I) :
    ∃ P : Finset I, S ⊆ P ∧ P.card ≤ S.card+1 ∧ Graph (slice C {i} x) P := by
  have cut : ∀ y, y ∈ slice C {i} x ↔ y ∈ C ∧ y i = x i := by
    intro y
    simp [slice_iff]
  by_cases one : ∀ y ∈ C, y i = x i
  · have whole : slice C {i} x = C := by
      ext y
      rw [cut]
      exact ⟨And.left,fun h => ⟨h,one y h⟩⟩
    exact ⟨S,Subset.refl _,by omega,whole.symm ▸ g⟩
  obtain ⟨j,hj,a,ha,b,hb,diff,flip,other⟩ := edge g hx i one
  refine ⟨insert j S,subset_insert _ _,(card_insert_le ..),?_⟩
  let P := insert j S
  have same : ∀ z : Input I, ∀ k ∉ P, move a b z k = z k := by
    intro z k hk
    have h : k ≠ j ∧ k ∉ S := by simpa [P] using hk
    exact stays (other k h.2 h.1)
  have no : ∀ y ∈ slice C {i} x, ∀ z ∈ slice C {i} x,
      (∀ k ∉ P, y k = z k) → y = z := by
    intro y hy z hz eq
    obtain ⟨my,vy⟩ := (cut y).mp hy
    obtain ⟨mz,vz⟩ := (cut z).mp hz
    by_cases e : y j = z j
    · apply unique g my mz
      intro k hk
      by_cases kj : k = j
      · subst k; exact e
      exact eq k (by simp [P,kj,hk])
    have tr : move a b y = z := by
      apply unique g (aff a ha b hb y my) mz
      intro k hk
      by_cases kj : k = j
      · subst k; exact flips flip e
      have kp : k ∉ P := by simp [P,kj,hk]
      exact (same y k kp).trans (eq k kp)
    have unequal : move a b y i ≠ y i := by
      unfold move
      exact (show ∀ l m n : Bool, l ≠ m → ((l ^^ m) ^^ n) ≠ n by decide) _ _ _ diff
    exact False.elim (unequal ((congrFun tr i).trans (vz.trans vy.symm)))
  intro seed
  obtain ⟨y,hy,ey⟩ := (g seed).exists
  have extension : ∃ z ∈ slice C {i} x, ∀ k ∉ P, z k = seed k := by
    by_cases e : y i = x i
    · exact ⟨y,(cut y).mpr ⟨hy,e⟩,fun k hk => ey k (fun h => hk (mem_insert_of_mem h))⟩
    exact ⟨move a b y,(cut _).mpr ⟨aff a ha b hb y hy,flips diff e⟩,
      fun k hk => (same y k hk).trans (ey k (fun h => hk (mem_insert_of_mem h)))⟩
  obtain ⟨z,mz,ez⟩ := extension
  exact ⟨z,⟨mz,ez⟩,fun t ht => no t ht.1 z mz
    (fun k hk => (ht.2 k hk).trans (ez k hk).symm)⟩

theorem expose_many (g : Graph C S) (aff : Affine C) (hx : x ∈ C) (T : Finset I) :
    ∃ P : Finset I, S ⊆ P ∧ P.card ≤ S.card+T.card ∧ Graph (slice C T x) P := by
  induction T using Finset.induction_on with
  | empty =>
    have e : slice C ∅ x = C := by ext; simp [slice_iff]
    exact ⟨S,Subset.refl _,by simp,e.symm ▸ g⟩
  | @insert i T hi ih =>
    obtain ⟨P,sub,bound,gr⟩ := ih
    have eq : slice C (insert i T) x = slice (slice C T x) {i} x := by
      ext y
      simp [slice_iff,and_assoc,and_left_comm,and_comm]
    have hs : x ∈ slice C T x := slice_iff.mpr ⟨hx,fun _ _ => rfl⟩
    obtain ⟨P',le,size,w⟩ := expose gr (slice_affine aff) hs i
    rw [eq,card_insert_of_not_mem hi]
    exact ⟨P',sub.trans le,by omega,w⟩

end Direct.Pivots
