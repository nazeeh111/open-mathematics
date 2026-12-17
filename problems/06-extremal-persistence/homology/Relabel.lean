import FlagHomology

/-! Relabeling invariance and vanishing for cones. Both arguments work
with signed edges, including in characteristic two. -/

namespace FlagPersistence

open Module Submodule

set_option maxRecDepth 4096

def Adj (g : Graph) (x y : Vertex) : Prop :=
  (x < y ∧ hasEdge g (x, y) = true) ∨ (y < x ∧ hasEdge g (y, x) = true)

instance (g : Graph) (x y : Vertex) : Decidable (Adj g x y) := by
  unfold Adj
  infer_instance

variable {g h : Graph} {x y z : Vertex}

theorem Adj.symm (a : Adj g x y) : Adj g y x := Or.symm a

theorem Adj.ne (a : Adj g x y) : x ≠ y :=
  a.elim (fun h => h.1.ne) (fun h => h.1.ne')

theorem Adj.edge (a : Adj g x y) (xy : x < y) : hasEdge g (x, y) = true :=
  a.elim And.right (fun h => (xy.asymm h.1).elim)

def Iso (g h : Graph) : Prop :=
  ∃ σ : Equiv.Perm Vertex, ∀ x y, Adj g x y ↔ Adj h (σ x) (σ y)

theorem Iso.refl (g : Graph) : Iso g g := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem Iso.symm (i : Iso g h) : Iso h g := by
  obtain ⟨σ, a⟩ := i
  exact ⟨σ.symm, fun x y => by simpa using (a (σ.symm x) (σ.symm y)).symm⟩

variable (K : Type*) [Field K]

def dart (x y : Vertex) : Coordinate → K :=
  if x < y then orientedEdge K (x, y)
  else if y < x then -orientedEdge K (y, x) else 0

theorem dart_lt (xy : x < y) : dart K x y = orientedEdge K (x, y) := if_pos xy

@[simp] theorem dart_same (x : Vertex) : dart K x x = 0 := by simp [dart]

theorem dart_rev (x y : Vertex) : dart K y x = -dart K x y := by
  rcases lt_trichotomy x y with xy | rfl | yx
  · simp [dart, xy, xy.asymm]
  · simp
  · simp [dart, yx, yx.asymm]

def circuit (x y z : Vertex) := dart K x y + dart K y z - dart K x z

theorem circuit_rotate (x y z : Vertex) : circuit K y z x = circuit K x y z := by
  unfold circuit
  rw [dart_rev K x z, dart_rev K x y]
  abel

theorem circuit_flip (x y z : Vertex) : circuit K x z y = -circuit K x y z := by
  unfold circuit
  rw [dart_rev K y z]
  abel

theorem dart_mem (a : Adj g x y) : dart K x y ∈ chains K g := by
  have asc {u v : Vertex} (lt : u < v) (he : hasEdge g (u,v) = true) :
      dart K u v ∈ chains K g := by
    rw [dart_lt K lt]
    exact subset_span ⟨(u,v), ⟨(mem_edges u v).mpr lt, he⟩, rfl⟩
  rcases a with ⟨lt, e⟩ | ⟨lt, e⟩
  · exact asc lt e
  · rw [dart_rev K y x]
    exact (chains K g).neg_mem (asc lt e)

theorem circuit_mem (a : Adj g x y) (b : Adj g y z) (c : Adj g x z) :
    circuit K x y z ∈ boundaries K g := by
  have ordered {u v w : Vertex} (uv : u < v) (vw : v < w)
      (p : Adj g u v) (q : Adj g v w) (r : Adj g u w) :
      circuit K u v w ∈ boundaries K g := by
    have face : hasFace g (u, v, w) = true := by
      simp [hasFace, p.edge uv, q.edge vw, r.edge (uv.trans vw)]
    unfold circuit
    rw [dart_lt K uv, dart_lt K vw, dart_lt K (uv.trans vw)]
    exact subset_span ⟨(u, v, w), ⟨(mem_triples u v w).mpr ⟨uv, vw⟩, face⟩, rfl⟩
  have least {u v w : Vertex} (uv : u < v) (uw : u < w)
      (p : Adj g u v) (q : Adj g v w) (r : Adj g u w) :
      circuit K u v w ∈ boundaries K g := by
    rcases lt_or_gt_of_ne q.ne with vw | wv
    · exact ordered uv vw p q r
    · rw [circuit_flip K u w v]
      exact (boundaries K g).neg_mem (ordered uw wv r q.symm p)
  rcases lt_or_gt_of_ne a.ne with xy | yx
  · rcases lt_or_gt_of_ne c.ne with xz | zx
    · exact least xy xz a b c
    · rw [circuit_rotate K z x y]
      exact least zx (zx.trans xy) c.symm a b.symm
  · rcases lt_or_gt_of_ne b.ne with yz | zy
    · rw [← circuit_rotate K x y z]
      exact least yz yx b c.symm a.symm
    · rw [circuit_rotate K z x y]
      exact least (zy.trans yx) zy c.symm a b.symm

noncomputable section

/-- Linear extension from a finite coordinate basis. -/
def extendLinear {n m : ℕ} (f : Fin n → Fin m → K) :
    (Fin n → K) →ₗ[K] (Fin m → K) :=
  ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight (f i)

@[simp] theorem extendLinear_unit {n m : ℕ} (f : Fin n → Fin m → K) (i : Fin n) :
    extendLinear K f (unitVector K i) = f i := by
  unfold extendLinear
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [unitVector]
  · intro j _ h
    simp [unitVector, Ne.symm h]
  · simp

def pushEdge (σ : Equiv.Perm Vertex) :=
  extendLinear K (fun i : Coordinate => dart K (σ (idx.symm i).1) (σ (idx.symm i).2))

def pushVertex (σ : Equiv.Perm Vertex) :=
  extendLinear K (fun i : Vertex => unitVector K (σ i))

theorem push_dart (σ : Equiv.Perm Vertex) (x y : Vertex) :
    pushEdge K σ (dart K x y) = dart K (σ x) (σ y) := by
  rcases lt_trichotomy x y with xy | rfl | yx
  · rw [dart_lt K xy]
    simp [pushEdge, orientedEdge]
  · simp
  · rw [dart_rev K y x, dart_lt K yx, map_neg, dart_rev K (σ y) (σ x)]
    simp [pushEdge, orientedEdge]

theorem dart_endpoints (a : Adj g x y) : boundary K (dart K x y) = endpoints K (x,y) := by
  rcases lt_or_gt_of_ne a.ne with xy | yx
  · rw [dart_lt K xy, boundary_edge]
  · rw [dart_rev K y x, dart_lt K yx, map_neg, boundary_edge]
    simp [endpoints]

theorem three_ranks_le (iso : Iso g h) :
    finrank K (chains K g) ≤ finrank K (chains K h) ∧
    finrank K (vertexBoundaries K g) ≤ finrank K (vertexBoundaries K h) ∧
    finrank K (boundaries K g) ≤ finrank K (boundaries K h) := by
  obtain ⟨σ, e⟩ := iso
  have liftAdj {u v : Vertex} (a : u < v) (b : hasEdge g (u,v) = true) :
      Adj h (σ u) (σ v) := (e _ _).mp (Or.inl ⟨a, b⟩)
  have back (u v : Vertex) (lt : u < v) :
      pushEdge K σ.symm (dart K (σ u) (σ v)) = orientedEdge K (u, v) := by
    exact (push_dart K σ.symm (σ u) (σ v)).trans (by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact dart_lt K lt)
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (Submodule.finrank_map_le (pushEdge K σ.symm) (chains K h))
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨⟨u, v⟩, ⟨huv, he⟩, rfl⟩
    have lt := (mem_edges u v).mp huv
    exact ⟨_, dart_mem K (liftAdj lt he), back u v lt⟩
  · apply le_trans _ (Submodule.finrank_map_le (pushVertex K σ.symm) (vertexBoundaries K h))
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨⟨u, v⟩, ⟨huv, he⟩, rfl⟩
    have a := liftAdj ((mem_edges u v).mp huv) he
    have pt : endpoints K (σ u, σ v) ∈ vertexBoundaries K h := by
      rw [← map_chains, ← dart_endpoints K a]
      exact ⟨_, dart_mem K a, rfl⟩
    exact ⟨_, pt, by simp [pushVertex, endpoints]⟩
  · apply le_trans _ (Submodule.finrank_map_le (pushEdge K σ.symm) (boundaries K h))
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨⟨u, v, w⟩, ⟨ht, he⟩, rfl⟩
    obtain ⟨uv, vw⟩ := (mem_triples u v w).mp ht
    simp only [hasFace, Bool.and_eq_true] at he
    have t := circuit_mem K (liftAdj uv he.1.1) (liftAdj vw he.1.2)
      (liftAdj (uv.trans vw) he.2)
    refine ⟨_, t, ?_⟩
    unfold circuit
    rw [map_sub, map_add, back u v uv, back v w vw, back u w (uv.trans vw)]
    rfl

theorem betti_iso (iso : Iso g h) : betti K g = betti K h := by
  obtain ⟨a, b, c⟩ := three_ranks_le K iso
  obtain ⟨a', b', c'⟩ := three_ranks_le K iso.symm
  rw [betti_eq, betti_eq, a.antisymm a', b.antisymm b', c.antisymm c']

theorem cone_zero (v : Vertex) (hv : ∀ w, v ≠ w → Adj g v w) : betti K g = 0 := by
  let s := extendLinear K (fun w : Vertex => dart K v w)
  have atVertex (u : Vertex) : s (unitVector K u) = dart K v u := extendLinear_unit _ _ _
  have ht (x y : Vertex) (a : Adj g x y) : circuit K v x y ∈ boundaries K g := by
    by_cases hx : v = x
    · subst x
      simp [circuit]
    by_cases hy : v = y
    · subst y
      simp [circuit, dart_rev K v x]
    exact circuit_mem K (hv x hx) a (hv y hy)
  have fill (x) (hx : x ∈ chains K g) : x - s (boundary K x) ∈ boundaries K g := by
    unfold chains generators at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨⟨u, w⟩, ⟨hp, he⟩, rfl⟩ := h
      have lt := (mem_edges u w).mp hp
      have co := ht u w (Or.inl ⟨lt, he⟩)
      rw [boundary_edge, endpoints, map_sub, atVertex, atVertex]
      unfold circuit at co
      rw [dart_lt K lt] at co
      convert co using 1
      abel
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact (boundaries K g).add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, map_smul, ← smul_sub]
      exact (boundaries K g).smul_mem a hx
  have le : cycles K g ≤ boundaries K g := by
    intro x hx
    have hx' := LinearMap.mem_ker.mp hx.2
    simpa only [hx', map_zero, sub_zero] using fill x hx.1
  have hd : betti K g + finrank K (boundaries K g) = finrank K (cycles K g) :=
    quotientDim_add K (boundaries_le_cycles K g)
  have e := le.antisymm (boundaries_le_cycles K g)
  rw [e] at hd
  omega

end

end FlagPersistence
