import ThinVertices
import Residue

/-! Translate a finite list of diagonal runs to surface panels.
    The same certificate proves that the run representation has no
    duplicate cells. -/
namespace Nets.Certificate
open Thin

def diagonal (x y : Nat) : Nat → List Cell
  | 0 => []
  | k+1 => (x+k,y+k) :: diagonal x y k

def cells (s : List Run) := s.flatMap fun r => diagonal r.x r.y r.n

def Chart.lifted (c : Chart) (p : Cell) : Cell :=
  (p.1+(2*c.a-c.u%(2*c.a)),p.2+(2*c.b-c.v%(2*c.b)))

def Chart.label (c : Chart) (p : Cell) : Cell :=
  ((c.lifted p).1 % (2*c.a), (c.lifted p).2 % (2*c.b))

def Chart.addr (c : Chart) (p : Cell) := c.code p.1 p.2
def Chart.both (c : Chart) (p : Cell) := c.pair p.1 p.2

theorem unpack (c : Chart) (s : List Run) :
    entries c s = c.fixed ++ (cells s).flatMap c.both := by
  have core (x y k : Nat) :
      along c x y k = (diagonal x y k).flatMap c.both := by
    induction k with
    | zero => rfl
    | succ k ih => rw [diagonal,along,List.flatMap_cons,ih]; rfl
  have e : codes c = fun r => (diagonal r.x r.y r.n).flatMap c.both := by
    funext r
    exact core r.x r.y r.n
  simp only [entries,cells,List.flatMap_assoc,e]

theorem address_lt {c : Chart} {p : Cell} (h : addressed c.a c.b p) :
    c.addr p < c.total := by
  have g := Nat.mul_le_mul_right (2*c.b) h.1
  rw [Nat.succ_mul] at g
  have := h.2
  unfold Chart.addr Chart.code Chart.total
  omega

theorem decode_unique {c : Chart} {p q : Cell} (hp : addressed c.a c.b p)
    (hq : addressed c.a c.b q) (e : c.addr p=c.addr q) : p=q := by
  unfold Chart.addr Chart.code at e
  have held {i j y z w : Nat} (hy : y<w) (eq : i*w+y=j*w+z) : j≤i := by
    apply Classical.byContradiction
    intro gt
    have a : i.succ≤j := by omega
    have t := Nat.mul_le_mul_right w a
    rw [Nat.succ_mul] at t
    omega
  have ex := Nat.le_antisymm (held hq.2 e.symm) (held hp.2 e)
  rw [ex] at e
  exact Prod.ext ex (Nat.add_left_cancel e)

theorem fixed_iff {c : Chart} (ha : 1<c.a) (hb : 1<c.b) {p : Cell}
    (hp : addressed c.a c.b p) :
    c.addr p ∈ c.fixed ↔ seam c.a p.1 ∧ seam c.b p.2 := by
  have e (x y : Nat) (hx : x≤c.a) (hy : y≤c.b) :
      c.addr p=c.code x y ↔ p.1=x ∧ p.2=y := by
    have hq : addressed c.a c.b (x,y) := ⟨by dsimp; omega,by dsimp; omega⟩
    constructor
    · intro v
      rw [decode_unique hp hq v]
      simp
    · rintro ⟨f,g⟩
      simp [Chart.addr,f,g]
  simp only [Chart.fixed,List.mem_cons,List.not_mem_nil,or_false,
    e 0 0 (by omega) (by omega),e 0 c.b (by omega) (by omega),
    e c.a 0 (by omega) (by omega),e c.a c.b (by omega) (by omega),
    seam,Bool.or_eq_true,beq_iff_eq]
  omega

theorem both_values (c : Chart) (p : Cell) : c.both p =
    [c.addr (c.label p),c.addr (opposite c.a c.b (c.label p))] := rfl

theorem label_bounds (c : Chart) (ha : 1<c.a) (hb : 1<c.b) (p : Cell) :
    addressed c.a c.b (c.label p) :=
  ⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega)⟩

theorem disjoint_pairs {c : Chart} {l : List Cell} (nd : (l.flatMap c.both).Nodup)
    {p q : Cell} (hp : p∈l) (hq : q∈l) {i : Nat}
    (hi : i∈c.both p) (hj : i∈c.both q) : p=q := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hp with e|e <;> rcases List.mem_cons.mp hq with f|f
    · exact e.trans f.symm
    · subst p
      exact False.elim (cross i hi i (List.mem_flatMap.mpr ⟨q,f,hj⟩) rfl)
    · subst q
      exact False.elim (cross i hj i (List.mem_flatMap.mpr ⟨p,e,hi⟩) rfl)
    · exact ih tail e f

theorem disjoint_cells {c : Chart} {l : List Cell} (nd : (l.flatMap c.both).Nodup) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp nd
    refine List.nodup_cons.mpr ⟨fun e => ?_,ih tail⟩
    have hi : c.addr (c.label r) ∈ c.both r := by simp [both_values]
    exact cross _ hi _ (List.mem_flatMap.mpr ⟨r,e,hi⟩) rfl

abbrev Square (s : List Run) := { p // p ∈ cells s }

theorem read_sheet {c : Chart} {s : List Run} (ha : 1<c.a) (hb : 1<c.b)
    (h : covers c s) : (cells s).Nodup ∧
      Signed c.a c.b (fun p : Square s => c.label p.val) := by
  unfold covers at h
  rw [unpack] at h
  have nd := h.symm.nodup List.nodup_range
  obtain ⟨_,body,cross⟩ := List.pairwise_append.mp nd
  refine ⟨disjoint_cells body,?_,?_,?_⟩
  · intro p
    have b := label_bounds c ha hb p.val
    refine ⟨b,fun both => ?_⟩
    have here : c.addr (c.label p.val) ∈ c.both p.val := by simp [both_values]
    exact cross _ ((fixed_iff ha hb b).mpr both) _
      (List.mem_flatMap.mpr ⟨p.val,p.property,here⟩) rfl
  · intro p hp
    have all := h.mem_iff.mpr (List.mem_range.mpr (address_lt hp.1))
    have hit := (List.mem_append.mp all).resolve_left (mt (fixed_iff ha hb hp.1).mp hp.2)
    obtain ⟨q,good,mem⟩ := List.mem_flatMap.mp hit
    refine ⟨⟨q,good⟩,?_⟩
    have b := label_bounds c ha hb q
    simp only [both_values,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e
    · exact Or.inl (decode_unique b hp.1 e.symm)
    · have ob : addressed c.a c.b (opposite c.a c.b (c.label q)) :=
        ⟨(neg_axis b.1).1,(neg_axis b.2).1⟩
      exact Or.inr (decode_unique ob hp.1 e.symm)
  · intro i j p f g
    have mem (q : Square s)
        (v : Has c.a c.b (fun r : Square s => c.label r.val) q p) :
        c.addr p ∈ c.both q.val := by
      simp only [both_values,List.mem_cons,List.not_mem_nil,or_false]
      exact Or.imp (fun e => congrArg c.addr e.symm)
        (fun e => congrArg c.addr e.symm) v
    exact Subtype.ext (disjoint_pairs body i.property j.property (mem i f) (mem j g))

theorem physical {c : Chart} {s : List Run} (ha : 1<c.a) (hb : 1<c.b)
    (h : covers c s) : (cells s).Nodup ∧
      Panels c.a c.b (fun p : Square s => face c.a c.b (c.label p.val)) :=
  ⟨(read_sheet ha hb h).1,(read_sheet ha hb h).2.panel_bijection ha hb⟩

theorem cells_length (s : List Run) : (cells s).length = count s := by
  have diag (x y k : Nat) : (diagonal x y k).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [diagonal,List.length_cons,ih]
  induction s with
  | nil => rfl
  | cons r s ih =>
    change ((diagonal r.x r.y r.n) ++ cells s).length = r.n + count s
    rw [List.length_append,diag,ih]

def Chart.vertexAt (c : Chart) (p : Cell) :=
  Thin.vertex c.a c.b (c.lifted p).1 (c.lifted p).2

theorem label_reduce (c : Chart) (p : Cell) :
    residue c.a c.b (c.lifted p).1 (c.lifted p).2 = c.label p := by
  have r (a i : Nat) : reduce a i = i%(2*a) := by
    unfold reduce
    rw [show 2*(a:Int)=↑(2*a) by omega,← Int.ofNat_emod]
    rfl
  simp only [residue,r,Chart.label]

def Agrees (c : Chart) (s : List Run) :=
  ∀ p ∈ cells s, ∃ r t : Bool, ∀ u v : Bool,
    c.vertexAt (p.1+Thin.unit u,p.2+Thin.unit v) =
      panelPoint c.a c.b (face c.a c.b (c.label p)) (u ^^ r) (v ^^ t)

theorem corners {c : Chart} {s : List Run} (ha : 1<c.a) (hb : 1<c.b)
    (h : covers c s) : Agrees c s := by
  intro p hp
  have legal := (read_sheet ha hb h).2.legal ⟨p,hp⟩
  change Legal c.a c.b (c.label p) at legal
  rw [← label_reduce] at legal
  obtain ⟨r,t,g⟩ := four_corners ha hb _ _ legal
  refine ⟨r,t,fun u v => ?_⟩
  rw [← label_reduce,← g]
  unfold Chart.vertexAt
  have e (x y z : Nat) : (↑(x+y+z):Int) = ↑(x+z)+↑y := by omega
  simp only [Chart.lifted,e]

def SheetMap (c : Chart) (s : List Run) :=
  (cells s).Nodup ∧ Panels c.a c.b (fun p : Square s => face c.a c.b (c.label p.val)) ∧ Agrees c s

theorem sheet_map {c : Chart} {s : List Run} (ha : 1<c.a) (hb : 1<c.b)
    (h : covers c s) : SheetMap c s :=
  ⟨(physical ha hb h).1,(physical ha hb h).2,corners ha hb h⟩

#print axioms sheet_map
end Nets.Certificate
