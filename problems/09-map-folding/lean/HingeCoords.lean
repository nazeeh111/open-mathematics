import Addresses
import PieceEdges

/-!
The directed hinge relation has a computable orientation on every
adjacent pair. We first check that each listed hinge occupies an edge
of the physical grid, with its prescribed side.
-/

namespace ThreeRows.Columns
open Lift Transmission

variable {f : Program} {i s p a b r t k : Nat} {x y : Cell}

def direction (f : Program) (x y : Cell) (p : Nat) : Bool :=
  if x.i = y.i then
    if x.s = y.s then decide ((⟨x.a,y.a,p⟩ : Arrow) ∈ internal f x.s x.i)
    else decide (x.s < y.s)
  else x.i == lowPass f (min x.i y.i) (row f x)

theorem turn_order (f : Program) (i r : Nat) :
    (lowPass f i r = i ∧ highPass f i r = i+1) ∨
    (lowPass f i r = i+1 ∧ highPass f i r = i) := by
  unfold lowPass highPass Program.src Program.dst
  cases f.forward i <;> cases mirrorRow (i%2 == 1) r <;> simp

theorem end_index (f : Program) (d : Bool) (i r : Nat) :
    (endCell f d i r).i = i := by cases d <;> rfl

theorem end_row (f : Program) (d : Bool) (i r : Nat) :
    row f (endCell f d i r) = r := by
  cases d
  · have p := width_pos f (finish f) i
    exact row_site (f := f) (s := finish f) (i := i) (c := widthAt f (finish f) i - 1)
      (by omega) r
  · exact row_site (width_pos f 0 i) r

theorem orients (h : Hinge f x y p) :
    direction f x y p = true ∧ direction f y x p = false := by
  cases h with
  | @piece s i hs hi e he =>
    have neg := ((geometry f s i).1 e he).2.2.1
    simp [direction,he,neg]
  | cut _ _ _ => simp [direction,B,F]
  | @turn i r hi hr =>
    have t := turn_order f i r
    have ne : lowPass f i r ≠ highPass f i r := by omega
    have m : min (lowPass f i r) (highPass f i r) = i := by omega
    have n : min (highPass f i r) (lowPass f i r) = i := by omega
    simp only [direction,end_index,ne,ne.symm,if_false,end_row,m,n]
    simp [ne.symm]

def successor (f : Program) (x y : Cell) (p : Nat) :=
  (row f x + 1 = row f y ∧ col f x = col f y ∧ p = 2 + row f x) ∨
  (row f x = row f y ∧ col f x + 1 = col f y ∧ p = col f x % 2)

def neighbors (f : Program) (x y : Cell) (p : Nat) :=
  successor f x y p ∨ successor f y x p

theorem neighbors.swap (h : neighbors f x y p) : neighbors f y x p := h.symm

theorem is_interior (hs : s ≤ finish f) (h : adj (widthAt f s i) (style f s) a b p) :
    neighbors f ⟨s,i,a⟩ ⟨s,i,b⟩ p := by
  let w := widthAt f s i
  let v := a / w
  let c := a % w
  have pos : 0 < w := width_pos f s i
  have vc : v*w+c = a := by
    unfold v c
    rw [Nat.mul_comm,Nat.div_add_mod]
  have e : (⟨s,i,a⟩ : Cell) = site f i s v c := by rw [site,show widthAt f s i = w by rfl,vc]
  have hc : c < widthAt f s i := Nat.mod_lt a pos
  rcases h with ⟨rfl,hd,rfl⟩|⟨rfl,_,rfl⟩
  · have q : (⟨s,i,a+1⟩ : Cell) = site f i s v (c+1) := by
      rw [site,show widthAt f s i = w by rfl,← Nat.add_assoc,vc]
    have hd' : c+1 < widthAt f s i := hd
    rw [e,q]
    rcases opposite hs hd' with g|g
    · exact .inl (.inr (by rw [row_site hc,row_site hd',col_site hc,col_site hd']; exact ⟨rfl,g.1,g.2.symm⟩))
    · exact .inr (.inr (by rw [row_site hc,row_site hd',col_site hc,col_site hd']; exact ⟨rfl,g.1,g.2.symm⟩))
  · have q : (⟨s,i,a+widthAt f s i⟩ : Cell) = site f i s (v+1) c := by
      rw [site,Nat.succ_mul,show widthAt f s i = w by rfl]
      congr 1
      omega
    rw [e,q]
    exact .inl (.inl (by rw [row_site hc,row_site hc,col_site hc,col_site hc]; exact ⟨rfl,rfl,rfl⟩))

theorem is_cut (hs : s < finish f) (i r : Nat) :
    neighbors f (B f s i r) (F f (s+1) i r) (lastPage (style f s)) := by
  have pos := width_pos f s i
  have a : widthAt f s i - 1 < widthAt f s i := by omega
  have b := width_pos f (s+1) i
  have h := inside (Nat.succ_le_of_lt hs) b
  have g := (width_facts f s i).2.2.2
  have al := alignment f i (Nat.le_of_lt hs)
  have even := even_before f i
  have len := even_length f i
  rw [plus] at h
  let t := start f i s + (widthAt f s i - 1)
  have phase : t%2 = lastPage (style f s) := by unfold t; omega
  have next : start f i (s+1)+0 = t+1 := by unfold t; rw [plus]; omega
  have lim : t+1 < length f i := by unfold t; omega
  let z := fun u => before f i + rev i (length f i) u
  have ef : full f i s (widthAt f s i-1) = z t := rfl
  have eg : full f i (s+1) 0 = z (t+1) := by unfold z full; rw [next]
  change neighbors f (site f i s r (widthAt f s i - 1)) (site f i (s+1) r 0) _
  by_cases e : i%2 = 0
  · left; right
    rw [row_site a,row_site b,col_site a,col_site b,ef,eg,← phase]
    simp only [z,rev,e,if_true]
    exact ⟨True.intro,by omega,by omega⟩
  · right; right
    rw [row_site a,row_site b,col_site a,col_site b,ef,eg,← phase]
    simp only [z,rev,if_neg e]
    exact ⟨True.intro,by omega,by omega⟩

theorem end_col (f : Program) (d : Bool) (i r : Nat) :
    col f (endCell f d i r) = before f i + rev i (length f i)
      (if d then 0 else length f i-1) := by
  cases d
  · have pos := width_pos f (finish f) i
    have h : widthAt f (finish f) i - 1 < widthAt f (finish f) i := by omega
    change col f (site f i (finish f) r (widthAt f (finish f) i - 1)) =
      before f i + rev i (length f i) (length f i-1)
    rw [col_site h,full,show start f i (finish f) + (widthAt f (finish f) i - 1) =
      length f i - 1 by rw [length,plus]; omega]
  · exact col_site (width_pos f 0 i) r

theorem ends_meet (f : Program) (i r : Nat) :
    col f (endCell f (i%2 == 1) i r) + 1 = before f (i+1) ∧
    col f (endCell f (i%2 == 1) (i+1) r) = before f (i+1) := by
  have h := pass_size f i
  rw [end_col,end_col,more]
  simp only [rev,beq_iff_eq]
  repeat' first | split | omega

theorem is_turn (f : Program) (i r : Nat) :
    successor f (endCell f (i%2 == 1) i r) (endCell f (i%2 == 1) (i+1) r) 1 := by
  have p := ends_meet f i r
  have even := even_before f (i+1)
  exact .inr ⟨by rw [end_row,end_row],by omega,by omega⟩

theorem end_valid (hi : i < f.p) (hr : r < 3) (d : Bool) :
    IsCell f (endCell f d i r) := by
  cases d
  · exact (terminal_cells (Nat.le_refl _) hi hr).2
  · exact (terminal_cells (Nat.zero_le _) hi hr).1

theorem hinge_sites (h : Hinge f x y p) :
    IsCell f x ∧ IsCell f y ∧ neighbors f x y p := by
  cases h with
  | @piece s i hs hi e he =>
    obtain ⟨l,u,_,pos⟩ := (geometry f s i).1 e he
    refine ⟨⟨hs,hi,l⟩,⟨hs,hi,u⟩,?_⟩
    rcases pos with pos|pos
    · exact is_interior hs pos
    · exact (is_interior hs pos).swap
  | @cut s i t hs hi ht =>
    exact ⟨(terminal_cells (Nat.le_of_lt hs) hi ht).2,
      (terminal_cells hs hi ht).1,is_cut hs i t⟩
  | @turn i t hi ht =>
    have a := end_valid (f := f) (i := i) (by omega) ht (i%2 == 1)
    have b := end_valid hi ht (i%2 == 1)
    have h := is_turn f i t
    rcases turn_order f i t with u|u <;> rw [u.1,u.2]
    · exact ⟨a,b,.inl h⟩
    · exact ⟨b,a,.inr h⟩

end ThreeRows.Columns
