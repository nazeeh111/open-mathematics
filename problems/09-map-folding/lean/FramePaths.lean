import FrameEnds

/-!
Read row A from the physical join out to the last cell of the inner
guard (left) or its first cell (right). Indices 0..13 and 14..27 name
the corresponding cells in the two passes, in aligned column order.
-/

namespace ThreeRows.Frames
open Transmission Ports Lift Shape

def point (f : Program) (right : Bool) (i c : Nat) : Cell :=
  let s := outerSlot f right
  if c < 7 then ⟨s,i,c⟩ else ⟨s+1,i,c-7⟩

def pathCell (f : Program) (right : Bool) (i u : Nat) :=
  point f right (i + u/14) (u%14)

def pathRank (f : Program) (a : Readings) (right : Bool) (i u : Nat) :=
  let s := outerGuard f right
  if u%14 < 7 then a s (i+u/14) (u%14)
  else a (s+1) (i+u/14) (u%14-7+14)

def model (right : Bool) :=
  let e := if right then 0 else 13
  let span := if right then [1,2,3,4,5,6,7,8,9,10,11,12,13] else
    [12,11,10,9,8,7,6,5,4,3,2,1,0]
  book (e,e+14) (span.map (fun x => (x,x+14)))

theorem page_indices (f : Program) (a : Readings) (left : Bool) (i : Nat) :
    pageEdges f a left i =
      ((model (!left)).1.map (ranks (pathRank f a (!left) i)),
       (model (!left)).2.map (ranks (pathRank f a (!left) i))) := by
  cases left <;> rfl

theorem path_rank (f : Program) (w : Stack) (right : Bool) (i : Nat) :
    pathRank f (reading f w) right i = w ∘ pathCell f right i := by
  funext u
  unfold pathRank pathCell point
  simp only [Function.comp_apply]
  split
  · exact end_G _ _ _ _ _
  · rw [end_g,show reflectCell (u%14-7+14) = u%14-7 by unfold reflectCell; omega]

def IsLink (right : Bool) (p : Nat) (e : Edge) :=
  e.1 < 28 ∧ e.2 < 28 ∧
    ((∃ a < 2, ∃ c < 13, p = c%2 ∧
       (e = (14*a+c,14*a+c+1) ∨ e = (14*a+c+1,14*a+c))) ∨
     (p = 1 ∧ e = if right then (13,27) else (0,14)))

instance (r p e) : Decidable (IsLink r p e) := by unfold IsLink; infer_instance

theorem links : ∀ d : Bool,
    (∀ e ∈ (model d).1, IsLink d 0 e) ∧ (∀ e ∈ (model d).2, IsLink d 1 e) := by
  decide +kernel

def OnPage (f : Program) (x y : Cell) (p : Nat) := Hinge f x y p ∨ Hinge f y x p

private theorem reverse_page {f x y p} (h : OnPage f x y p) : OnPage f y x p := Or.symm h

def horizontal (d : Piece) (c p : Nat) :=
  (⟨c,c+1,p⟩ : Arrow) ∈ edges d ∨ (⟨c+1,c,p⟩ : Arrow) ∈ edges d

instance (d c p) : Decidable (horizontal d c p) := by unfold horizontal; infer_instance

theorem same_row : ∀ c < 6,
    horizontal .upright c (c%2) ∧ horizontal .reflected c ((c+7)%2) := by decide +kernel

variable {f : Program} {w : Stack} {i j k s t c : Nat} {right : Bool}

theorem point_cell (hi : i < f.p) (hc : c < 14) (right : Bool) :
    IsCell f (point f right i c) := by
  have run := outer_run f i right
  have slot := outer_bound f right
  have w₁ : widthAt f (outerSlot f right) i = 7 := by rw [widthAt,run.1.1]; rfl
  have w₂ : widthAt f (outerSlot f right+1) i = 7 := by rw [widthAt,run.2.1]; rfl
  unfold point
  dsimp only
  split <;> simp only [IsCell,w₁,w₂] <;> omega

theorem inner_row (hi : i < f.p) (hc : c < 13) (right : Bool) :
    OnPage f (point f right i c) (point f right i (c+1)) (c%2) := by
  have run := outer_run f i right
  have slot := outer_bound f right
  have eq₁ : internal f (outerSlot f right) i = edges .upright := by
    rw [internal,run.1.1,run.1.2]; rfl
  have eq₂ : internal f (outerSlot f right+1) i = edges .reflected := by
    rw [internal,run.2.1,run.2.2]; rfl
  rcases Nat.lt_trichotomy c 6 with lt|eq|gt
  · have e := (same_row c lt).1
    unfold horizontal at e
    rw [← eq₁] at e
    simp only [point,if_pos (show c < 7 by omega),if_pos (show c+1 < 7 by omega)]
    rcases e with e|e
    · exact .inl (.piece (Nat.le_of_lt slot) hi e)
    · exact .inr (.piece (Nat.le_of_lt slot) hi e)
  · subst c
    have e := Hinge.cut slot hi (show 0 < 3 by decide)
    rw [run.1.2] at e
    simp only [F,B,widthAt,run.1.1,run.2.1] at e
    exact .inl e
  · have e := (same_row (c-7) (by omega)).2
    unfold horizontal at e
    rw [← eq₂,show c-7+7 = c by omega] at e
    simp only [point,if_neg (show ¬c < 7 by omega),if_neg (show ¬c+1 < 7 by omega),
      show c+1-7 = c-7+1 by omega]
    rcases e with e|e
    · exact .inl (.piece slot hi e)
    · exact .inr (.piece slot hi e)

theorem center_contact (hi : i+1 < f.p) (hd : (i%2 == 1) = !right) :
    let c := if right then 13 else 0
    OnPage f (point f right i c) (point f right (i+1) c) 1 := by
  have step := Hinge.turn hi (show 0 < 3 by decide)
  have endeq (j : Nat) : endCell f (i%2 == 1) j 0 =
      point f right j (if right then 13 else 0) := by
    rw [hd]
    cases right
    · rfl
    · simp [endCell,point,outerSlot,spot_before,B,widthAt,actual,last,Block.south]
  rw [endeq,endeq] at step
  unfold lowPass highPass Program.src Program.dst at step
  dsimp only
  split at step <;> split at step <;> first | exact .inl step | exact .inr step

theorem contact (hi : i+1 < f.p) (hd : (i%2 == 1) = !right)
    {e : Edge} {p : Nat} (h : IsLink right p e) :
    OnPage f (pathCell f right i e.1) (pathCell f right i e.2) p := by
  rcases h.2.2 with ⟨a,ha,c,hc,rfl,h₁|h₁⟩ | ⟨rfl,h₁⟩
  · rw [h₁]
    have h := inner_row (i := i+a) (f := f) (by omega) hc right
    simp only [pathCell,show (14*a+c)/14 = a by omega, show (14*a+c+1)/14 = a by omega,
      show (14*a+c)%14 = c by omega,show (14*a+c+1)%14 = c+1 by omega]
    exact h
  · rw [h₁]
    have h := inner_row (i := i+a) (f := f) (by omega) hc right
    simp only [pathCell,show (14*a+c)/14 = a by omega, show (14*a+c+1)/14 = a by omega,
      show (14*a+c)%14 = c by omega,show (14*a+c+1)%14 = c+1 by omega]
    exact reverse_page h
  · rw [h₁]
    cases right <;> exact center_contact hi hd

end ThreeRows.Frames
