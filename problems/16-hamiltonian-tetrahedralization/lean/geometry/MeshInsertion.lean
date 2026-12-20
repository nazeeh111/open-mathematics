import TwoPlaneSection

/-!
Replacing a tetrahedron in a Hamiltonian mesh by a path through a larger
convex region. The new region may have additional vertices. The interface
test uses linear supports only on the previously shared faces. No
assumption of a global order or of cross intersections of the new cells
is made. The statement uses the original real-coordinate mesh predicate.
-/

noncomputable section
open Set
open scoped Classical
namespace PolytopeGeometry

variable {n m : ℕ} {H K A : Finset Space}
  {h : Fin n → Finset Space} {k : Fin m → Finset Space}

/-- The replacement overlaps the old hull exactly in the distinguished
    tetrahedron. Every face shared with a retained cell is exposed in K.
    The last two fields specify which end owns each required contact. -/
structure Insertion (r : Fin n) (H K A : Finset Space)
    (h : Fin n → Finset Space) (k : Fin m → Finset Space) : Prop where
  old : H ⊆ A
  added : K ⊆ A
  union : convexHull ℝ (H : Set Space) ∪ convexHull ℝ (K : Set Space) =
    convexHull ℝ (A : Set Space)
  overlap : convexHull ℝ (H : Set Space) ∩ convexHull ℝ (K : Set Space) =
    convexHull ℝ (h r : Set Space)
  exposed : ∀ i, i ≠ r → ∃ (L : Space →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ v ∈ h i ∩ h r, L v = b) ∧
    (∀ v ∈ K, v ∉ h i ∩ h r → L v < b)
  enter : ∀ (i : Fin n) (j : Fin m), i.val + 1 = r.val → j.val = 0 → h i ∩ h r ⊆ k j
  leave : ∀ (i : Fin n) (j : Fin m), r.val + 1 = i.val → j.val + 1 = m → h r ∩ h i ⊆ k j

/-- The path splice, including the cases of an end cell and a one-cell patch. -/
def splice {α : Type} (r : Fin n) (f : Fin n → α) (g : Fin m → α)
    (i : Fin (n + m - 1)) : α :=
  if a : i.val < r.val then f ⟨i.val, by omega⟩
  else if b : i.val < r.val + m then g ⟨i.val - r.val, by omega⟩
  else f ⟨i.val - m + 1, by omega⟩

variable {r : Fin n}

theorem splice_old {α : Type} {f : Fin n → α} {g : Fin m → α}
    (i : Fin n) (hi : i ≠ r) :
    ∃ j, splice r f g j = f i := by
  have ne : i.val ≠ r.val := fun e => hi (Fin.ext e)
  by_cases c : i.val < r.val
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp [splice, c]
  · refine ⟨⟨i.val - 1 + m, by omega⟩, ?_⟩
    unfold splice
    simp only
    split
    · omega
    split
    · omega
    congr 1
    apply Fin.ext
    simp only
    omega

theorem splice_new {α : Type} {f : Fin n → α} {g : Fin m → α} (r : Fin n)
    (j : Fin m) : ∃ i, splice r f g i = g j := by
  refine ⟨⟨r.val + j.val, by omega⟩, ?_⟩
  simp [splice, Nat.not_lt.mpr (Nat.le_add_right r.val j.val), j.isLt]

theorem splice_inj {α : Type} {f : Fin n → α} {g : Fin m → α}
    (a : Function.Injective f) (b : Function.Injective g)
    (sep : ∀ i, i ≠ r → ∀ j, f i ≠ g j) :
    Function.Injective (splice r f g) := by
  intro i j eq
  apply Fin.ext
  unfold splice at eq
  split at eq <;> split at eq
  all_goals try split at eq
  all_goals try split at eq
  all_goals
    first
    | have w := congrArg Fin.val (a eq)
      simp only at w
      omega
    | have w := congrArg Fin.val (b eq)
      simp only at w
      omega
    | exact (sep _ (by intro h'; have q := congrArg Fin.val h'; simp only at q; omega) _ eq).elim
    | exact (sep _ (by intro h'; have q := congrArg Fin.val h'; simp only at q; omega) _ eq.symm).elim

theorem exposed_restrict {D F : Set Space} {z : Space} (L : Space →ₗ[ℝ] ℝ) (b : ℝ)
    (eq : ∀ x ∈ F, L x = b) (strict : ∀ x ∈ D, x ∉ F → L x < b)
    (hd : z ∈ convexHull ℝ D) (hf : z ∈ convexHull ℝ F) :
    z ∈ convexHull ℝ (D ∩ F) := by
  have plane : L z = b := (convexHull_min eq (convex_hyperplane L.isLinear b)) hf
  have off : convexHull ℝ (D \ F) ⊆ {x | L x < b} :=
    convexHull_min (fun x hx => strict x hx.1 hx.2) (convex_halfSpace_lt L.isLinear b)
  by_cases full : (D ∩ F).Nonempty
  · by_cases other : (D \ F).Nonempty
    · have cut : convexHull ℝ (D \ F) ∩ {x | L x = b} ⊆ convexHull ℝ (D ∩ F) := by
        intro x h'
        exact (ne_of_lt (show L x < b from off h'.1) h'.2).elim
      rw [← plane_section_eq_base full other L b (fun x hx => eq x hx.2) cut]
      refine ⟨convexHull_mono ?_ hd, plane⟩
      intro x hx
      exact if h' : x ∈ F then Or.inl ⟨hx,h'⟩ else Or.inr ⟨hx,h'⟩
    · refine convexHull_mono ?_ hd
      intro x hx
      exact ⟨hx, Classical.byContradiction fun hn => other ⟨x,hx,hn⟩⟩
  · have sub : D ⊆ D \ F := fun x hx => ⟨hx, fun hy => full ⟨x,hx,hy⟩⟩
    exact (ne_of_lt (show L z < b from off (convexHull_mono sub hd)) plane).elim

variable (old : HamiltonianMesh H h) (added : HamiltonianMesh K k)
  (glue : Insertion r H K A h k)
include old added glue

theorem pinned_shared {i : Fin n} (hi : i ≠ r) (j : Fin m) :
    h i ∩ k j ⊆ h i ∩ h r := by
  obtain ⟨L,b,tight,strict⟩ := glue.exposed i hi
  intro v hv
  obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
  have part : v ∈ convexHull ℝ (h r : Set Space) := by
    rw [← glue.overlap]
    exact ⟨subset_convexHull ℝ _ ((old.tetra i).2.1 left),
           subset_convexHull ℝ _ ((added.tetra j).2.1 right)⟩
  have common : v ∈ convexHull ℝ ((h i : Set Space) ∩ (h r : Set Space)) := by
    rw [← old.meets i r]
    exact ⟨subset_convexHull ℝ _ left,part⟩
  rw [← Finset.coe_inter] at common
  have val : L v = b :=
    (convexHull_min (show (↑(h i ∩ h r) : Set Space) ⊆ {x | L x = b} from tight)
      (convex_hyperplane L.isLinear b)) common
  exact Classical.byContradiction fun hn => (strict v ((added.tetra j).2.1 right) hn).ne val

theorem cross_meets {i : Fin n} (hi : i ≠ r) (j : Fin m) :
    convexHull ℝ (h i : Set Space) ∩ convexHull ℝ (k j : Set Space) =
    convexHull ℝ ((h i : Set Space) ∩ (k j : Set Space)) := by
  refine Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨a,b⟩
  have part : x ∈ convexHull ℝ (h r : Set Space) := by
    rw [← glue.overlap]
    exact ⟨convexHull_mono (Finset.coe_subset.mpr (old.tetra i).2.1) a,
           convexHull_mono (Finset.coe_subset.mpr (added.tetra j).2.1) b⟩
  have common : x ∈ convexHull ℝ (↑(h i ∩ h r) : Set Space) := by
    rw [Finset.coe_inter, ← old.meets i r]
    exact ⟨a,part⟩
  obtain ⟨L,c,tight,strict⟩ := glue.exposed i hi
  have cut := exposed_restrict L c tight
    (fun v hv => strict v ((added.tetra j).2.1 hv)) b common
  refine convexHull_mono ?_ cut
  exact fun v hv => ⟨(Finset.mem_inter.mp hv.2).1, hv.1⟩

theorem splice_distinct : Function.Injective (splice r h k) := by
  apply splice_inj old.distinct added.distinct
  intro i hi j eq
  have sub : h i ⊆ h r := by
    intro v hv
    have hv' : v ∈ k j := eq ▸ hv
    exact (Finset.mem_inter.mp
      (pinned_shared old added glue hi j (Finset.mem_inter.mpr ⟨hv,hv'⟩))).2
  apply hi
  apply old.distinct
  apply Finset.eq_of_subset_of_card_le sub
  rw [(old.tetra r).1, (old.tetra i).1]

theorem splice_meets (i j : Fin (n + m - 1)) :
    convexHull ℝ (↑(splice r h k i : Finset Space) : Set Space) ∩ convexHull ℝ (↑(splice r h k j : Finset Space) : Set Space) =
    convexHull ℝ ((↑(splice r h k i : Finset Space) : Set Space) ∩ (↑(splice r h k j : Finset Space) : Set Space)) := by
  have alt (u : Fin (n + m - 1)) :
      (∃ s, s ≠ r ∧ splice r h k u = h s) ∨ (∃ t, splice r h k u = k t) := by
    unfold splice
    split
    · left
      refine ⟨_, ?_, rfl⟩
      intro e
      have q := congrArg Fin.val e
      simp only at q
      omega
    split
    · exact Or.inr ⟨_, rfl⟩
    · left
      refine ⟨_, ?_, rfl⟩
      intro e
      have q := congrArg Fin.val e
      simp only at q
      omega
  rcases alt i with ⟨s, ns, es⟩ | ⟨s, es⟩ <;>
    rcases alt j with ⟨t, nt, et⟩ | ⟨t, et⟩ <;> rw [es, et]
  · exact old.meets s t
  · exact cross_meets old added glue ns t
  · rw [Set.inter_comm, cross_meets old added glue nt s, Set.inter_comm]
  · exact added.meets s t

theorem splice_follows (i j : Fin (n + m - 1)) (succ : i.val + 1 = j.val) :
    (splice r h k i ∩ splice r h k j).card = 3 := by
  have step {s t : Fin n} (a : s.val + 1 = t.val) : (h s ∩ h t).card = 3 := by
    simpa only [Finset.filter_mem_eq_inter] using old.follows s t a
  have inside {s t : Fin m} (a : s.val + 1 = t.val) : (k s ∩ k t).card = 3 := by
    simpa only [Finset.filter_mem_eq_inter] using added.follows s t a
  have entry (s : Fin n) (t : Fin m) (a : s.val + 1 = r.val) (b : t.val = 0) :
      (h s ∩ k t).card = 3 := by
    have ne : s ≠ r := by intro e; subst s; omega
    have eq : h s ∩ k t = h s ∩ h r := by
      apply Finset.Subset.antisymm (pinned_shared old added glue ne t)
      intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, glue.enter s t a b hv⟩
    rw [eq, step a]
  have exit' (t : Fin m) (s : Fin n) (a : r.val + 1 = s.val) (b : t.val + 1 = m) :
      (k t ∩ h s).card = 3 := by
    have ne : s ≠ r := by intro e; subst s; omega
    have eq : k t ∩ h s = h r ∩ h s := by
      apply Finset.Subset.antisymm
      · rw [Finset.inter_comm, Finset.inter_comm (h r)]
        exact pinned_shared old added glue ne t
      · intro v hv
        exact Finset.mem_inter.mpr ⟨glue.leave s t a b hv, (Finset.mem_inter.mp hv).2⟩
    rw [eq, step a]
  have pos := added.nonempty
  unfold splice
  repeat' split
  all_goals
    first
    | omega
    | apply step; simp only; omega
    | apply inside; simp only; omega
    | apply entry <;> simp only <;> omega
    | apply exit' <;> simp only <;> omega

theorem insertion_mesh : HamiltonianMesh A (splice r h k) := by
  have tetra (i : Fin (n+m-1)) : (splice r h k i).card = 4 ∧
      splice r h k i ⊆ A ∧ affineSpan ℝ (↑(splice r h k i : Finset Space) : Set Space) = ⊤ := by
    have l (s : Fin n) : (h s).card = 4 ∧ h s ⊆ A ∧ affineSpan ℝ (h s : Set Space) = ⊤ :=
      ⟨(old.tetra s).1, Finset.Subset.trans (old.tetra s).2.1 glue.old, (old.tetra s).2.2⟩
    have u (s : Fin m) : (k s).card = 4 ∧ k s ⊆ A ∧ affineSpan ℝ (k s : Set Space) = ⊤ :=
      ⟨(added.tetra s).1, Finset.Subset.trans (added.tetra s).2.1 glue.added, (added.tetra s).2.2⟩
    unfold splice
    repeat' split
    all_goals first | exact l _ | exact u _
  have pos : 0 < n+m-1 := by
    have h₀ := added.nonempty
    have h₁ := old.nonempty
    omega
  refine ⟨pos, splice_distinct old added glue, tetra, ?_,
    splice_meets old added glue, ?_⟩
  · refine Subset.antisymm (Set.iUnion_subset (fun i =>
      convexHull_mono (Finset.coe_subset.mpr (tetra i).2.1))) ?_
    have patch : convexHull ℝ (K : Set Space) ⊆
        ⋃ i, convexHull ℝ (↑(splice r h k i : Finset Space) : Set Space) := by
      rw [← added.covers]
      apply Set.iUnion_subset
      intro j
      obtain ⟨i,eq⟩ := splice_new (f:=h) (g:=k) r j
      intro v hv
      exact Set.mem_iUnion.mpr ⟨i, by rw [eq]; exact hv⟩
    rw [← glue.union]
    refine Set.union_subset ?_ patch
    rw [← old.covers]
    apply Set.iUnion_subset
    intro i
    by_cases e : i = r
    · rw [e, ← glue.overlap]
      exact Set.Subset.trans Set.inter_subset_right patch
    obtain ⟨j,eq⟩ := splice_old (f:=h) (g:=k) i e
    intro v hv
    exact Set.mem_iUnion.mpr ⟨j, by rw [eq]; exact hv⟩
  · intro i j a
    rw [Finset.filter_mem_eq_inter]
    exact splice_follows old added glue i j a

#print axioms splice_old
#print axioms splice_new
#print axioms splice_inj
#print axioms exposed_restrict
#print axioms pinned_shared
#print axioms cross_meets
#print axioms splice_distinct
#print axioms splice_meets
#print axioms splice_follows
#print axioms insertion_mesh

end PolytopeGeometry
