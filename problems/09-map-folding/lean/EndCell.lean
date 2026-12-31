import CapFill

/-! Mark the two exterior languages. A first piece may have one letter,
but that option must not prevent a longer first piece at the same index. -/
namespace Morgan.Chart
open DiskWords

def piece (t : Tape) (Z A : Test) (p : Bool) (s : Slice) : Bool :=
  ((s.len==1) && decide (s.letter t 0 < 2)) ||
  (if p then
    ((s.letter t (s.len-1)==3) && A s.init.flip && Z s.init.flip) ||
    ((s.letter t 0==3) && A s.tail && Z s.tail)
  else
    ((s.letter t (s.len-1)==3) && A s.init) ||
    ((s.letter t 0==3) && A s.tail.flip))

def parts (t : Tape) (Z A E : Test) (p : Bool) (s : Slice) : Bool :=
  (s.len==0) || scan s.len fun k =>
    piece t Z A p (s.take (k+1)) && E (s.drop (k+1))

def Ready (t : Tape) (L n : Nat) (E : Test) (p : Bool) : Prop :=
  ∀ s : Slice, s.Fits L → s.len<n → (E s=true ↔ Parts p (s.read t))

variable {L n : Nat} {t : Tape} {s : Slice} {A Z E : Test} {p : Bool}

theorem piece_sound (u : Balanced t L Z) (v : Available t L n A)
    (h : s.Fits L) (a : 0<s.len) (b : s.len≤n) (g : piece t Z A p s=true) :
    Piece p (s.read t) := by
  have f : s.init.Fits L := h.take (by omega)
  have r : s.tail.Fits L := h.drop (by omega)
  have i : s.init.len<n := by simp;omega
  have j : s.tail.len<n := by simp;omega
  have w : s.read t=s.init.read t++[s.letter t (s.len-1)] := s.right t a
  have y : s.read t=s.letter t 0::s.tail.read t := s.left t a
  cases p <;> simp only [piece,Bool.false_eq_true,if_false,if_true,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  · rcases g with ⟨k,m⟩|⟨k,m⟩|⟨k,m⟩
    · rw [s.one t k];exact .mark m
    · rw [w,k];exact .aboveRight ((v _ f i).mp m)
    rw [y,k]
    simpa using (Piece.aboveLeft ((v _ r.flip j).mp m))
  rcases g with ⟨k,m⟩|⟨⟨k,m⟩,z⟩|⟨⟨k,m⟩,z⟩
  · rw [s.one t k];exact .mark m
  · rw [w,k]
    simpa using (Piece.floorRight ((v _ f.flip i).mp m) ((u _ f.flip).mp z))
  rw [y,k]
  exact .floorLeft ((v _ r j).mp m) ((u _ r).mp z)

theorem piece_complete (u : Balanced t L Z) (v : Available t L n A)
    (h : s.Fits L) (a : 0<s.len) (b : s.len≤n) (g : Piece p (s.read t)) :
    piece t Z A p s=true := by
  have f : s.init.Fits L := h.take (by omega)
  have r : s.tail.Fits L := h.drop (by omega)
  have i : s.init.len<n := by simp;omega
  have j : s.tail.len<n := by simp;omega
  have z := s.size t
  generalize e : s.read t = w at g z
  cases g with
  | mark m =>
    have k := (Slice.first e).1
    simp only [List.length_singleton] at z
    simp [piece,←z,k,m]
  | aboveRight l =>
    obtain ⟨o,k⟩ := Slice.last e
    change s.init.read t=_ at o
    have m := (v _ f i).mpr (o.symm ▸ l)
    simp [piece,k,m]
  | aboveLeft l =>
    obtain ⟨k,o⟩ := Slice.first e
    change s.tail.read t=_ at o
    have m := (v _ r.flip j).mpr (by simpa [o])
    simp [piece,k,m]
  | floorRight l c =>
    obtain ⟨o,k⟩ := Slice.last e
    change s.init.read t=_ at o
    have m := (v _ f.flip i).mpr (by simpa [o])
    have d := (u _ f.flip).mpr (by simpa [o])
    simp [piece,k,m,d]
  | floorLeft l c =>
    obtain ⟨k,o⟩ := Slice.first e
    change s.tail.read t=_ at o
    have m := (v _ r j).mpr (by rw [o];exact l)
    have d := (u _ r).mpr (by rw [o];exact c)
    simp [piece,k,m,d]

theorem parts_iff (u : Balanced t L Z) (v : Available t L s.len A)
    (w : Ready t L s.len E p) (h : s.Fits L) :
    parts t Z A E p s=true ↔ Parts p (s.read t) := by
  simp only [parts,Bool.or_eq_true,beq_iff_eq,scan_true,Bool.and_eq_true]
  constructor
  · rintro (j|⟨k,b,a,d⟩)
    · rw [List.eq_nil_of_length_eq_zero ((s.size t).trans j)]
      exact .nil
    rw [s.split t (show k+1≤s.len by omega)]
    exact .cons (piece_sound u v (h.take (by omega)) (by simp) (by simp;omega) a)
      ((w _ (h.drop (by omega)) (by simp;omega)).mp d)
  intro g
  have z := s.size t
  generalize e : s.read t = q at g z
  cases g with
  | nil => exact Or.inl z.symm
  | @cons x y a d =>
    have l : 0<x.length := by
      cases a <;> simp
    have i : x.length≤s.len := by rw [List.length_append] at z;omega
    obtain ⟨o,k⟩ := Slice.decode e
    right
    refine ⟨x.length-1,by omega,?_⟩
    rw [Nat.sub_add_cancel l]
    exact ⟨piece_complete u v (h.take i) l i (by rwa [o]),
      (w _ (h.drop i) (by simp;omega)).mpr (by rwa [k])⟩

#print axioms parts_iff
end Morgan.Chart
