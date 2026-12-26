import StripSlots
import BoundarySums

/-! The schedule consumes the required marks with matching times.
The original input has one event at each interior vertex, together
with the events at its two free ends. -/
namespace Morgan.Comb
open Sweep Disk

def cyc (v : Strip) (i : Nat) :=
  read (token v i) (direction v (previous v.period i))
    (cell v (previous v.period i)) (cell v i)

def atVertex (v : Strip) (k : Nat) (W : List Cut) (i : Nat) :=
  clock (layout v k) W (rot v.period k i)

def note (v : Strip) (k : Nat) (W : List Cut) (q : Price) (i : Nat) :=
  q (atVertex v k W i) (cyc v i)

def dates (v : Strip) (k : Nat) (W : List Cut) (i : Nat) : Appointment :=
  (atVertex v k W i,event v i)

variable {v : Strip} {i j k : Nat} {E W : List Cut} {y : Nat → Nat}

theorem twins (hk : k < v.period) (m : Mesh (layout v k) E)
    (w : Measured (layout v k) E W y) (lo : 0 < i) (hi : i < v.n) :
    atVertex v k W i = atVertex v k W (v.period-i) := by
  let x := rot v.period k i
  let z := rot v.period k (v.period-i)
  have e : Disk.Paired (layout v k) (min x z) (max x z) := by
    intro c h
    cases c with
    | zero =>
      have l : 2 ≤ x := (rot_bounds hk (Nat.lt_trans hi (by unfold Strip.period; omega))).1
      have r : 2 ≤ z := (rot_bounds hk (by unfold Strip.period; omega)).1
      change (min x z ≤ 0 ∧ _ ↔ min x z ≤ 1 ∧ _)
      omega
    | succ a =>
      have ha : a < v.n := h
      have e := reflected_event v.n hk lo hi ha
      change min x z ≤ outSlot v k a ∧ outSlot v k a < max x z ↔
        min x z ≤ backSlot v k a ∧ backSlot v k a < max x z at e
      have u : (layout v k).u (a+1) = if v.dir a then outSlot v k a else backSlot v k a := rfl
      have d : (layout v k).v (a+1) = if v.dir a then backSlot v k a else outSlot v k a := rfl
      rw [u,d]
      split
      · exact e
      exact e.symm
  have t := same_time (slots hk) m w (by omega) e
  change clock _ _ x = clock _ _ z
  by_cases a : x ≤ z
  · rw [Nat.min_eq_left a,Nat.max_eq_right a] at t; exact t.symm
  have b : z ≤ x := by omega
  rw [Nat.min_eq_right b,Nat.max_eq_left b] at t
  exact t

theorem stamped (p q h : Bool) (i : Nat) (f : Mark → Int) :
    bill (localEvent i p q h).marks f =
      f (read (glyph true p q h) p i (i+1)) +
      f (read (glyph false p q h) (!q) (i+1) i) := by
  cases p <;> cases q <;> cases h <;>
    simp [localEvent,Event.marks,Sweep.read,glyph,pulse,sign] <;> omega

theorem paired_mark (hk : k < v.period) (m : Mesh (layout v k) E)
    (w : Measured (layout v k) E W y) (lo : 0 < i) (hi : i < v.n) (q : Price) :
    amount q (dates v k W i) = note v k W q i + note v k W q (v.period-i) := by
  have h1 : previous v.period i = i-1 := if_neg (by omega)
  have h2 : previous v.period (v.period-i) = mirrorSlot v i := by
    unfold previous mirrorSlot Strip.period; split <;> omega
  have a := outbound (v := v) (i := i-1) (by omega)
  have b := outbound hi
  have c := inbound hi
  have d := inbound (v := v) (i := i-1) (by omega)
  have di : cell v (v.period-i) = i := by
    rw [show v.period-i = mirrorSlot v (i-1) by unfold mirrorSlot Strip.period; omega,d.1]
    omega
  simp only [amount,dates,note,cyc]
  rw [← twins hk m w lo hi,event,if_neg (by omega),if_neg (by omega),
    (half_token lo hi).1,(half_token lo hi).2,h1,h2,a.1,a.2.1,b.1,c.1,c.2.1,di,
    Nat.sub_add_cancel lo]
  -- The predecessor index in the bits is unchanged.
  exact stamped _ _ _ _ _

theorem ends_zero (n : 0 < v.n) (k : Nat) (W : List Cut) (q : Price) :
    amount q (dates v k W 0) = note v k W q 0 := by
  have u := outbound n
  have b := inbound n
  have e : previous v.period 0 = mirrorSlot v 0 := by simp [previous,mirrorSlot]
  unfold amount dates note cyc
  simp only [e,u.1,b.1,b.2.1,event,if_pos,Event.marks,bill_cons,bill_nil,Int.add_zero]
  rw [show token v 0 = 3 by simp [token]]
  cases v.dir 0 <;> rfl

theorem ends_far (n : 0 < v.n) (k : Nat) (W : List Cut) (q : Price) :
    amount q (dates v k W v.n) = note v k W q v.n := by
  have o := outbound (v := v) (i := v.n-1) (by omega)
  have c : cell v v.n = v.n := by
    unfold cell mirrorSlot Strip.period; split <;> omega
  have e : previous v.period v.n = v.n-1 := if_neg (by omega)
  unfold amount dates note cyc
  simp only [e,c,o.1,o.2.1,event,if_neg (Nat.ne_of_gt n),if_pos,Event.marks,bill_cons,bill_nil,
    Int.add_zero,Nat.sub_add_cancel n]
  rw [show token v v.n = 3 by simp [token]]
  cases v.dir (v.n-1) <;> rfl

theorem stamp_of_anchor (a : Anchor v k) (m : Mesh (layout v k) E)
    (w : Measured (layout v k) E W y) (q : Price) :
    note v k W q k = q 0 (cutOpen (layout v k)) := by
  have hd := turn a.pos a.index
  rw [a.reflex,a.starts] at hd
  have prev : direction v (previous v.period k) = false := by
    cases h : direction v (previous v.period k) <;> simp [h] at hd ⊢
  have f : readAt v.period k 2 = k := by simpa using inverse_r a.index a.index
  have lim : ¬v.period+1 < 2 := by have := a.index; omega
  unfold note atVertex cyc cutOpen
  rw [rot_self,anchor (slots a.index) m w,a.reflex,prev,whole_size]
  simp [layout,lim,f,last_before a.index,Sweep.read]

theorem stamp_other (a : Anchor v k) (W : List Cut) (q : Price)
    (i : Nat) (hi : i < v.period) (ne : i ≠ k) :
    note v k W q i = fee (layout v k) W q (rot v.period k i-1) := by
  let x := rot v.period k i
  have l : 2 < x := rot_ne a.index hi ne
  have mx : x ≤ v.period+1 := (rot_bounds a.index hi).2
  have rev : readAt v.period k x = i := inverse_r a.index hi
  have old := prev_at a.index (z := x-1) (by omega) (by omega)
  have ex : x-1+1 = x := by omega
  rw [ex,rev] at old
  change q (clock (layout v k) W x) (cyc v i) =
    q (clock (layout v k) W (x-1+1)) (letter (layout v k) (x-1))
  rw [ex]
  unfold letter
  simp only [layout,if_neg (show ¬x-1 < 2 by omega),if_neg (show ¬x < 2 by omega),ex,rev,
    ← old,cyc]

theorem full_cover (a : Anchor v k) : Cover (layout v k) (script v) := by
  refine ⟨slots a.index,turns a,rfl,positive a.pos,?_⟩
  intro E W y m w
  refine ⟨(List.range (v.n+1)).map (dates v k W),?_,?_⟩
  · intro f
    simp only [script,bill_map,dates]
  intro q
  have eq := doubled_sum (F := note v k W q) (G := fun i => amount q (dates v k W i))
    a.pos (ends_zero a.pos k W q) (ends_far a.pos k W q) (fun _ => fun lo hi => paired_mark a.index m w lo hi q)
  have rotEq := rotate_sum (F := note v k W q) (G := fee (layout v k) W q) a.index (stamp_other a W q)
  rw [total_range _ (v.n+1)] at eq
  have one : fee (layout v k) W q 0 = q (clock (layout v k) W 1) (.cap false 0 0) := rfl
  have two : fee (layout v k) W q 1 = q 0 (.cap true ((layout v k).col 2) 0) := by
    unfold fee
    rw [anchor (slots a.index) m w]
    rfl
  rw [stamp_of_anchor a m w] at rotEq
  rw [owed,bill_map,← eq]
  dsimp only
  change total _ (layout v k).size - 0 + _ = total _ v.period + _ + _
  have f0 := total_step (fee (layout v k) W q) 0
  have f1 := total_step (fee (layout v k) W q) 1
  rw [one] at f0
  rw [two] at f1
  rw [whole_size]
  rw [show total (fee (layout v k) W q) 0 = 0 by rfl] at f0
  rw [show 0+1 = (1:Nat) by rfl] at f0
  rw [show 1+1 = (2:Nat) by rfl] at f1
  omega

#print axioms full_cover
end Morgan.Comb
