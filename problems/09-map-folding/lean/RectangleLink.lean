import RowExtension
import StaticEquivalence
import Serialized

/-! Connect row duplication to the original Boolean assignment and
rank verifier. The numerical codes of the four sides agree with
Physical.side, including at the last column of an even-width map. -/
namespace ThreeRows.Rectangles
open MapFolding (Assignment Segment Cell Side Crease ValidStack)

variable {n : Nat}

def asSheet (m : Assignment n) : Sheet where
  height := 3
  width := n
  east := fun r c => ((r+c)%2 == 0) == Physical.eastBit m r c
  south := fun r c => ((r+c)%2 == 0) == Physical.southBit m r c

def pt (a : Cell n) : Point := ⟨a.1.val,a.2.val⟩

theorem pt_injective {a b : Cell n} (eq : pt a = pt b) : a = b := by
  simp only [pt,Point.mk.injEq] at eq
  exact Prod.ext (Fin.ext eq.1) (Fin.ext eq.2)

def desc (e : Crease n) := (pt e.lower, pt e.upper, Physical.side e.side)

private def orient (a b : Cell n) (s : Side) (m : Bool) : Crease n :=
  if (a.1.val + a.2.val)%2 == 0 then
    if m then ⟨a,b,s⟩ else ⟨b,a,s⟩
  else if m then ⟨b,a,s⟩ else ⟨a,b,s⟩

private theorem orientation (a b : Cell n) (s : Side) (v : Bool) :
    let d := ((a.1.val + a.2.val)%2 == 0) == v
    desc (orient a b s v) = (early (pt a) (pt b) d, late (pt a) (pt b) d, Physical.side s) := by
  unfold orient
  cases ((a.1.val + a.2.val)%2 == 0) <;> cases v <;> rfl

theorem across_desc (m : Assignment n) (r : Fin 3) (c : Fin (n-1)) :
    let a := Point.mk r.val c.val
    let b := Point.mk r.val (c.val+1)
    let d := (asSheet m).east r.val c.val
    desc (m.segment (.inr (r,c))) = (early a b d,late a b d,c.val%2) := by
  let s := if c.val%2 == 0 then Side.right else Side.left
  let a : Cell n := (r,⟨c.val, by omega⟩)
  let b : Cell n := (r,⟨c.val+1, by omega⟩)
  have e : Physical.eastBit m r.val c.val = m.verticalMountain (r,c) := by simp [Physical.eastBit]
  have h := orientation a b s (m.verticalMountain (r,c))
  rw [show Physical.side s = c.val%2 from Columns.east_page c.val] at h
  simp only [asSheet,e]
  exact h

theorem down_desc (m : Assignment n) (r : Fin 2) (c : Fin n) :
    let a := Point.mk r.val c.val
    let b := Point.mk (r.val+1) c.val
    let d := (asSheet m).south r.val c.val
    desc (m.segment (.inl (r,c))) = (early a b d,late a b d,2+r.val%2) := by
  let s := if r.val%2 == 0 then Side.bottom else Side.top
  have e : Physical.southBit m r.val c.val = m.horizontalMountain (r,c) := by simp [Physical.southBit]
  have h := orientation (r.castSucc,c) (r.succ,c) s (m.horizontalMountain (r,c))
  rw [show Physical.side s = 2+r.val from Columns.south_page r.isLt] at h
  simp only [asSheet,e,Nat.mod_eq_of_lt r.isLt]
  exact h

theorem retained_segment (m : Assignment n) (e : Segment n) :
    let u := desc (m.segment e)
    Edge (asSheet m) u.1 u.2.1 u.2.2 := by
  cases e with
  | inl h =>
    rcases h with ⟨r,c⟩
    rw [down_desc]
    exact Edge.down (r := r.val) (c := c.val) (by change r.val+1 < 3; omega) c.isLt
  | inr h =>
    rcases h with ⟨r,c⟩
    rw [across_desc]
    exact Edge.across (r := r.val) (c := c.val) r.isLt (by change c.val+1 < n; omega)

theorem all_segments (m : Assignment n) {x y p} (h : Edge (asSheet m) x y p) :
    ∃ e, pt (m.segment e).lower = x ∧ pt (m.segment e).upper = y ∧
      Physical.side (m.segment e).side = p := by
  suffices t : ∃ e, desc (m.segment e) = (x,y,p) by
    simpa only [desc,Prod.mk.injEq] using t
  cases h with
  | @across r c hr hc =>
    change c+1 < n at hc
    exact ⟨.inr (⟨r,hr⟩,⟨c,by omega⟩),across_desc _ _ _⟩
  | @down r c hr hc =>
    change r+1 < 3 at hr
    exact ⟨.inl (⟨r,by omega⟩,⟨c,hc⟩),down_desc _ _ _⟩

theorem sheet_equivalence (m : Assignment n) :
    Foldable (asSheet m) ↔ ∃ below, ValidStack m below := by
  constructor
  · rintro ⟨w,h⟩
    have inside (a : Cell n) : Inside (asSheet m) (pt a) := ⟨a.1.isLt,a.2.isLt⟩
    refine ⟨fun a b => w (pt a) < w (pt b),fun _ => Nat.lt_irrefl _,
      fun {_ _ _} a b => Nat.lt_trans a b,?_,?_,?_⟩
    · intro a b ne
      have d : w (pt a) ≠ w (pt b) :=
        fun e => ne (pt_injective (h.unique _ _ (inside a) (inside b) e))
      exact Nat.lt_or_gt_of_ne d
    · exact fun e => h.rises _ _ _ (retained_segment m e)
    · intro e d eq
      have a := retained_segment m e
      have b := retained_segment m d
      dsimp only [desc] at a b
      rw [eq] at a
      exact fun bad => bad.elim (h.pages _ _ _ _ _ a b) (h.pages _ _ _ _ _ b a)
  · intro h
    obtain ⟨rank,valid⟩ := (MapFolding.exists_rank_iff_validStack m).mpr h
    obtain ⟨_,_,total,dirs,pages⟩ := (MapFolding.check_iff m rank).mp valid
    let w : Layers := fun x => if p : x.row < 3 ∧ x.col < n then
      (rank (⟨x.row,p.1⟩,⟨x.col,p.2⟩)).val else 0
    have onPt (a : Cell n) : w (pt a) = (rank a).val := by simp [w,pt]
    have image (x : Point) (hx : Inside (asSheet m) x) : ∃ a : Cell n, pt a = x :=
      ⟨(⟨x.row,hx.1⟩,⟨x.col,hx.2⟩),rfl⟩
    refine ⟨w,?_,?_,?_⟩
    · intro x y hx hy e
      obtain ⟨a,rfl⟩ := image x hx
      obtain ⟨b,rfl⟩ := image y hy
      rw [onPt,onPt] at e
      by_cases d : a = b
      · rw [d]
      rcases total _ _ d with u|u
      · exact False.elim (Nat.ne_of_lt u e)
      · exact False.elim (Nat.ne_of_gt u e)
    · intro x y p h
      obtain ⟨e,rfl,rfl,_⟩ := all_segments m h
      rw [onPt,onPt]
      exact dirs e
    · intro x y u v p a b
      obtain ⟨e,rfl,rfl,s⟩ := all_segments m a
      obtain ⟨d,rfl,rfl,t⟩ := all_segments m b
      simp only [onPt]
      exact fun bad => pages e d (Physical.side_inj (s.trans t.symm)) (.inl bad)

end ThreeRows.Rectangles
