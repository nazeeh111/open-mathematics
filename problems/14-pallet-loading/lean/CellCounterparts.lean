import CellShuffles

/-!
Each contact has a corresponding contact in any interleaving of the
same tape. It keeps its kind, penetration and starting residue. The
equalities concern the actual geometric data of the two tapes.
-/
namespace PalletLoading.Cells.Section

variable {a b W H y i j : ℕ} {e f : Tape} {u v : Contact} {t : Bool}

theorem SameTape.symm (h : SameTape e f) : SameTape f e :=
  ⟨h.low.symm,h.high.symm,h.wall.symm,fun t => (h.lists t).symm⟩

theorem SameBoundary.symm {F G : Frame} (h : SameBoundary F G) : SameBoundary G F :=
  ⟨h.west.symm,h.east.symm,h.south.symm,h.north.symm⟩

theorem depths_cons (t : Bool) (u : Contact) (s : List Contact) :
    depths t (u::s) = if u.face.kind = t then u.depth :: depths t s else depths t s := by
  by_cases h : u.face.kind = t <;> simp [depths,List.filter_cons,h]

theorem depths_size (t : Bool) (s : List Contact) :
    (depths t s).length = number t (s.map Contact.face) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    by_cases h : u.face.kind = t <;> simp [depths_cons,number,h,ih]

theorem Placed.depth (h : Placed e u i j) :
    (depths u.face.kind e.contacts)[i]? = some u.depth := by
  obtain ⟨l,r,h,h1,_⟩ := h
  have split : depths u.face.kind e.contacts = depths u.face.kind l ++ u.depth :: depths u.face.kind r := by
    rw [h]
    simp [depths,List.filter_append,List.filter_cons]
  rw [split,←h1,←depths_size,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem placed_of_get {d : ℕ} {s : List Contact}
    (h : (depths t s)[i]? = some d) :
    ∃ l v r, s = l ++ v::r ∧ number t (l.map Contact.face) = i ∧ v.face.kind = t ∧ v.depth = d := by
  induction s generalizing i with
  | nil => simp [depths] at h
  | cons u s ih =>
    rw [depths_cons] at h
    by_cases same : u.face.kind = t
    · rw [if_pos same] at h
      cases i with
      | zero =>
        have e : u.depth = d := Option.some.inj h
        exact ⟨[],u,s,rfl,rfl,same,e⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨l,v,r,eq,len,key,d'⟩ := ih h
        exact ⟨u::l,v,r,by rw [eq]; rfl,by simp [number,same,len],key,d'⟩
    · rw [if_neg same] at h
      obtain ⟨l,v,r,eq,len,key,d'⟩ := ih h
      exact ⟨u::l,v,r,by rw [eq]; rfl,by simp [number,same,len],key,d'⟩

theorem Placed.counterpart (h : Placed e u i j) (same : SameTape e f) :
    ∃ v k, Placed f v i k ∧ v.face.kind = u.face.kind ∧ v.depth = u.depth := by
  have e' := h.depth
  rw [same.lists] at e'
  obtain ⟨l,v,r,eq,len,key,d⟩ := placed_of_get e'
  exact ⟨v,number (!v.face.kind) (l.map Contact.face),
    ⟨l,r,eq,by rw [key]; exact len,rfl⟩,key,d⟩

theorem exists_position (h : u ∈ e.contacts) : ∃ i j, Placed e u i j := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp h
  exact ⟨_,_,l,r,eq,rfl,rfl⟩

structure SamePlace (a b : ℕ) (u v : Contact) : Prop where
  kind : u.face.kind = v.face.kind
  depth : u.depth = v.depth
  residue : u.face.start % other a b u.face.kind = v.face.start % other a b v.face.kind

theorem same_place (l : Proper a b W H e) (r : Proper a b W H f)
    (same : SameTape e f) (hu : u ∈ e.contacts) :
    ∃ v ∈ f.contacts, SamePlace a b u v := by
  obtain ⟨i,j,h⟩ := exists_position hu
  obtain ⟨v,k,hv,hk,hd⟩ := h.counterpart same
  refine ⟨v,hv.mem,hk.symm,hd.symm,?_⟩
  rw [h.residue l,hv.residue r,same.low,hk]

/-- The entire set of dummy keys is invariant under shuffling. -/
theorem dummy_keys (l : Proper a b W H e) (r : Proper a b W H f)
    (same : SameTape e f) (y : ℕ) (top : Bool) {p : Piece}
    (hp : p ∈ dummies a b H y top e) :
    ∃ q ∈ dummies a b H y top f, pieceKey a b p = pieceKey a b q := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem,flag⟩ := List.mem_filter.mp hu
  obtain ⟨v,hv,matchData⟩ := same_place l r same mem
  have test : extraBit a b H y top v = true := by
    simpa only [extraBit,matchData.depth] using flag
  refine ⟨marked v,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,test⟩,rfl⟩,?_⟩
  exact Prod.ext matchData.kind matchData.residue

end PalletLoading.Cells.Section
