import UnitRank
import FlagHomology

/-!
The executable checker computes the dimensions of the edge space, the
image of the first boundary and the image of the second boundary. At each
insertion it processes precisely those generators that have just appeared.
Its success theorem concerns the quotient defined in FlagHomology.
-/

namespace FlagPersistence

open Submodule Module

set_option maxRecDepth 4096

def edgeCode (e : Edge) : Column := ⟨2 ^ (idx e).val, 0⟩

def endpointCode (e : Edge) : Column := ⟨2 ^ e.2.val, 2 ^ e.1.val⟩

def faceCode (t : Triangle) : Column :=
  ⟨2 ^ (idx (t.1, t.2.1)).val ||| 2 ^ (idx (t.2.1, t.2.2)).val,
    2 ^ (idx (t.1, t.2.2)).val⟩

variable (K : Type*) [Field K]

theorem decode_edge (e : Edge) :
    vector K 144 (edgeCode e) = orientedEdge K e := by
  ext j
  simp [edgeCode, vector, orientedEdge, unitVector, Nat.testBit_two_pow, Fin.val_inj]

theorem decode_endpoints (e : Edge) :
    vector K 12 (endpointCode e) = endpoints K e := by
  ext j
  simp [endpointCode, vector, endpoints, unitVector, Nat.testBit_two_pow, Fin.val_inj]

theorem decode_face (t : Triangle) (ht : t ∈ triples) :
    vector K 144 (faceCode t) = orientedBoundary K t := by
  obtain ⟨x, y, z⟩ := t
  have xy := ((mem_triples x y z).mp ht).1.ne
  have ne : idx (x, y) ≠ idx (y, z) := fun h => xy (congrArg Prod.fst (idx.injective h))
  ext j
  simp only [vector, faceCode, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, orientedBoundary, Pi.add_apply,
    Pi.sub_apply, orientedEdge, unitVector]
  by_cases h : idx (x, y) = j
  · have h' : idx (y, z) ≠ j := fun h' => ne (h.trans h'.symm)
    simp [h, h']
  · simp [h]

def layer {α : Type} (s : List α) (p q : α → Bool) (code : α → Column) : List Column :=
  (s.filter fun a => q a && !p a).map code

theorem layer_span {α : Type} {n : ℕ} (s : List α) (p q : α → Bool)
    (code : α → Column) (v : α → Fin n → K)
    (grow : ∀ a, p a = true → q a = true)
    (correct : ∀ a ∈ s, vector K n (code a) = v a) :
    generators K s p v ⊔ columns K n (layer s p q code) = generators K s q v := by
  unfold generators columns
  rw [← Submodule.span_union]
  apply congrArg (Submodule.span K)
  ext x
  constructor
  · rintro (⟨a, ⟨ha, hp⟩, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨a, ⟨ha, grow a hp⟩, rfl⟩
    · change c ∈ layer s p q code at hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hs, hq⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true] at hq
      exact ⟨a, ⟨hs, hq.1⟩, (correct a hs).symm⟩
  · rintro ⟨a, ⟨ha, hq⟩, rfl⟩
    by_cases hp : p a = true
    · exact Or.inl ⟨a, ⟨ha, hp⟩, rfl⟩
    · refine Or.inr ⟨code a, ?_, correct a ha⟩
      change code a ∈ layer s p q code
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hp, hq]⟩, rfl⟩

structure State where
  edgeRows : Rows
  endpointRows : Rows
  faceRows : Rows

def start : State := ⟨[], [], []⟩

def count (b : State) : ℕ :=
  b.edgeRows.length - b.endpointRows.length - b.faceRows.length

def advance (g : Graph) (e : Edge) (b : State) : Option State :=
  let g' := insertEdge g e
  (appendColumns 144 b.edgeRows (layer edges (hasEdge g) (hasEdge g') edgeCode)).bind fun c =>
  (appendColumns 12 b.endpointRows (layer edges (hasEdge g) (hasEdge g') endpointCode)).bind fun d =>
  (appendColumns 144 b.faceRows (layer triples (hasFace g) (hasFace g') faceCode)).bind fun f =>
    some ⟨c, d, f⟩

def checkFrom (g : Graph) (b : State) : List Edge → Option (List ℕ)
  | [] => some []
  | e :: es => (advance g e b).bind fun b' =>
      (checkFrom (insertEdge g e) b' es).bind fun t => some (count b' :: t)

def check (order : List Edge) := checkFrom 0 start order

structure Correct (g : Graph) (b : State) : Prop where
  edge : Represents K 144 b.edgeRows (chains K g)
  point : Represents K 12 b.endpointRows (vertexBoundaries K g)
  face : Represents K 144 b.faceRows (boundaries K g)

theorem initial : Correct K 0 start := by
  have h (e : Edge) : hasEdge 0 e = false := Nat.zero_testBit _
  have f (t : Triangle) : hasFace 0 t = false := by simp [hasFace, h]
  constructor
  · simpa [chains, generators, h, start] using empty_represents K 144
  · simpa [vertexBoundaries, generators, h, start] using empty_represents K 12
  · simpa [boundaries, generators, f, start] using empty_represents K 144

variable {K} {g : Graph} {b b' : State}

theorem Correct.advance {e : Edge} (hb : Correct K g b)
    (h : FlagPersistence.advance g e b = some b') : Correct K (insertEdge g e) b' := by
  simp only [FlagPersistence.advance, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨c, hc, d, hd, f, hf, rfl⟩ := h
  have h₁ := hb.edge.append hc
  have h₂ := hb.point.append hd
  have h₃ := hb.face.append hf
  unfold chains at h₁
  unfold vertexBoundaries at h₂
  unfold boundaries at h₃
  rw [layer_span K _ _ _ _ _ (edge_mono g e) (fun a _ => decode_edge K a)] at h₁
  rw [layer_span K _ _ _ _ _ (edge_mono g e) (fun a _ => decode_endpoints K a)] at h₂
  rw [layer_span K _ _ _ _ _ (face_mono g e) (decode_face K)] at h₃
  exact ⟨h₁, h₂, h₃⟩

theorem Correct.betti (hb : Correct K g b) : FlagPersistence.betti K g = count b := by
  rw [betti_eq, hb.edge.size, hb.point.size, hb.face.size]
  rfl

theorem trace_sound (hb : Correct K g b) {order : List Edge} {out : List ℕ}
    (h : checkFrom g b order = some out) : traceFrom K g order = out := by
  induction order generalizing g b out with
  | nil =>
    simpa only [checkFrom, Option.some.injEq, traceFrom] using h
  | cons e es ih =>
    simp only [checkFrom, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    have hs' := hb.advance hs
    rw [traceFrom, hs'.betti, ih hs' ht]

theorem check_sound (K : Type*) [Field K] {order : List Edge} {out : List ℕ}
    (h : check order = some out) : traceFrom K 0 order = out :=
  trace_sound (initial K) h

#print axioms FlagPersistence.check_sound

end FlagPersistence
