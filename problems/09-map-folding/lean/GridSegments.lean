import Neighbors
import PhysicalGrid

/-!
A fully labelled three-row map in the original MapFolding model.
For each segment we start with the natural order of its endpoints
(east or south), then set the MV bit by checkerboard parity.
-/
namespace ThreeRows.Columns
open Lift Transmission
open MapFolding (Segment Crease Side Assignment)

variable {f : Program} {i s p a b r t k c : Nat} {x y : Cell}

abbrev Face (f : Program) := MapFolding.Cell (columns f)
abbrev Seam (f : Program) := Segment (columns f)

def atFace (f : Program) (z : Face f) := localCell f z.1.val z.2.val

theorem atFace_valid (z : Face f) : IsCell f (atFace f z) := is_local z.1.isLt z.2.isLt

theorem atFace_inj {u v : Face f} (eq : atFace f u = atFace f v) : u = v := by
  have h : row f (atFace f u) = u.1.val ∧ col f (atFace f u) = u.2.val :=
    global_local _ u.2.isLt
  have g : row f (atFace f v) = v.1.val ∧ col f (atFace f v) = v.2.val :=
    global_local _ v.2.isLt
  rw [eq] at h
  exact Prod.ext (Fin.ext (h.1.symm.trans g.1)) (Fin.ext (h.2.symm.trans g.2))

def natural {n : Nat} : Segment n → Crease n
  | .inl (r,c) => ⟨(r.castSucc,c), (r.succ,c), if r.val % 2 == 0 then .bottom else .top⟩
  | .inr (r,c) =>
    ⟨(r,⟨c.val,by have := c.isLt; omega⟩), (r,⟨c.val+1,by have := c.isLt; omega⟩),
      if c.val % 2 == 0 then .right else .left⟩

def toggle {n : Nat} (d : Crease n) : Crease n := ⟨d.upper,d.lower,d.side⟩

def even {n : Nat} (z : MapFolding.Cell n) := (z.1.val + z.2.val) % 2 == 0

def arrowBit (f : Program) (d : Crease (columns f)) :=
  direction f (atFace f d.lower) (atFace f d.upper) (Physical.side d.side)

def mountain (f : Program) (d : Crease (columns f)) : Bool :=
  even d.lower == arrowBit f d

def assignment (f : Program) : Assignment (columns f) where
  horizontalMountain := fun e => mountain f (natural (.inl e))
  verticalMountain := fun e => mountain f (natural (.inr e))

theorem label (f : Program) (e : Seam f) :
    (assignment f).segment e =
      if arrowBit f (natural e) then natural e else toggle (natural e) := by
  let d := natural e
  have raw : (assignment f).segment e =
      if even d.lower then
        if mountain f d then d else toggle d
      else if mountain f d then toggle d else d := by
    cases e with
    | inl u => cases u; rfl
    | inr u => cases u; rfl
  rw [raw]
  change _ = if arrowBit f d then d else toggle d
  unfold mountain
  cases even d.lower <;> cases arrowBit f d <;> rfl

theorem south_page {r : Nat} (hr : r < 2) :
    Physical.side (if r%2 == 0 then .bottom else .top) = 2+r := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem east_page (c : Nat) :
    Physical.side (if c%2 == 0 then .right else .left) = c%2 := by
  have : c%2 = 0 ∨ c%2 = 1 := by omega
  rcases this with h|h <;> rw [h] <;> rfl

theorem incident (f : Program) (e : Seam f) :
    coupled f (atFace f (natural e).lower) (atFace f (natural e).upper)
      (Physical.side (natural e).side) := by
  cases e with
  | inl u =>
    rcases u with ⟨r,c⟩
    simp only [natural,south_page r.isLt]
    exact south r.isLt c.isLt
  | inr u =>
    rcases u with ⟨r,c⟩
    simp only [natural,east_page]
    exact east (f := f) (k := c.val) r.isLt (by have := c.isLt; omega)

theorem grid_hinge (f : Program) (e : Seam f) :
    let q := (assignment f).segment e
    Hinge f (atFace f q.lower) (atFace f q.upper) (Physical.side q.side) := by
  rw [label,arrowBit]
  rcases incident f e with h|h
  · rw [(orients h).1,if_pos rfl]
    exact h
  · rw [(orients h).2,if_neg (by decide)]
    exact h

theorem edge_of_successor (hx : IsCell f x) (hy : IsCell f y)
    (h : successor f x y p) :
    ∃ e : Seam f, atFace f (natural e).lower = x ∧
      atFace f (natural e).upper = y ∧ Physical.side (natural e).side = p := by
  obtain ⟨xr,xc,back⟩ := local_global hx
  obtain ⟨yr,yc,fwd⟩ := local_global hy
  rcases h with ⟨hr,hc,hp⟩|⟨hr,hc,hp⟩
  · have rx : row f x < 2 := by omega
    refine ⟨.inl (⟨row f x,rx⟩,⟨col f x,xc⟩),back,?_,(south_page rx).trans hp.symm⟩
    change localCell f (row f x+1) (col f x) = y
    rw [hr,hc,fwd]
  · have cx : col f x < columns f-1 := by omega
    refine ⟨.inr (⟨row f x,xr⟩,⟨col f x,cx⟩),back,?_,(east_page _).trans hp.symm⟩
    change localCell f (row f x) (col f x+1) = y
    rw [hr,hc,fwd]

theorem hinge_grid (h : Hinge f x y p) :
    ∃ e : Seam f, atFace f ((assignment f).segment e).lower = x ∧
      atFace f ((assignment f).segment e).upper = y ∧
      Physical.side ((assignment f).segment e).side = p := by
  obtain ⟨hx,hy,hxy⟩ := hinge_sites h
  rcases hxy with v|v
  · obtain ⟨e,a,b,q⟩ := edge_of_successor hx hy v
    refine ⟨e,?_⟩
    rw [label,arrowBit,a,b,q,(orients h).1,if_pos rfl]
    exact ⟨a,b,q⟩
  · obtain ⟨e,a,b,q⟩ := edge_of_successor hy hx v
    refine ⟨e,?_⟩
    rw [label,arrowBit,a,b,q,(orients h).2,if_neg (by decide)]
    exact ⟨b,a,q⟩

end ThreeRows.Columns
