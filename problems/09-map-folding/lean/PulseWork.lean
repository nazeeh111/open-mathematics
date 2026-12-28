import CircuitRoll

/-! Signed pulse weights and the two independent wall turns. -/
namespace Morgan.DiskWords
open Sweep

def unit (p : Bool) (b : Nat) : Int :=
  if b < 2 then (if p then sign b else -sign b) else 0

def flow : Bool → Word → Int
  | _, [] => 0
  | p, a::w => unit p a + flow (step p a) w

def Pulse.val (a : Pulse) : Int := unit (pos a.h) a.mark
def energy (s : List Pulse) := (s.map Pulse.val).sum

variable {p : Bool} {h k : Int} {x y : Word} {u v : List Pulse}

theorem flow_app (p : Bool) (x y : Word) :
    flow p (x++y) = flow p x + flow (run p x) y := by
  induction x generalizing p with
  | nil => simp [flow]
  | cons a x ih => simp [flow,ih,Int.add_assoc]

theorem energy_app (u v : List Pulse) : energy (u++v) = energy u + energy v := by
  induction u with
  | nil => simp [energy]
  | cons a u ih =>
    simp only [energy,List.cons_append,List.map_cons,List.sum_cons,Int.add_assoc] at ih ⊢
    rw [ih]

theorem Bent.energy_zero (t : Bent h x k) : flow (pos h) x = 0 := by
  induction t with
  | nil => rfl
  | up _ ih => rw [pos_inc] at ih; simpa [flow,unit,step] using ih
  | down _ ih => rw [pos_dec] at ih; simpa [flow,unit,step] using ih

theorem Track.energy_eq (t : Track h x k u) : flow (pos h) x = energy u := by
  induction t with
  | turns t => exact t.energy_zero
  | step t m _ ih =>
    rw [flow_app,t.energy_zero,t.run_eq,flow,DiskWords.step,if_pos m,ih,Int.zero_add]
    rfl

theorem Together.cancel {a b : Pulse} (t : Together a b) : a.val + b.val = 0 := by
  obtain ⟨m,n,x⟩ := t
  simp only [Pulse.val,unit,m,n,if_true]
  rcases x with ⟨e,f⟩|⟨e,d,v⟩
  · rw [e,f,pos_inc]
    cases pos a.h <;> simp <;> omega
  have l : pos b.h=false := by
    rcases v with v|v
    · rwa [v]
    rw [v,show a.h+2=a.h+1+1 by omega,pos_inc,pos_inc,e]; rfl
  rw [e,l,opposite m n d]
  simp; omega

theorem Weave.energy_eq (e : Weave u v) : energy u = energy v := by
  induction e with
  | nil => rfl
  | bare => rfl
  | app _ _ ih jh => rw [energy_app,energy_app,ih,jh]
  | @clasp a b x t _ ih =>
    have z : energy [] = 0 := rfl
    have v : energy [b] = b.val := by simp [energy]
    rw [show energy (a::(x++[b])) = a.val + energy (x++[b]) from rfl,energy_app,
      v,← ih,z,Int.zero_add,t.cancel]

end Morgan.DiskWords

namespace Morgan.Bank.Road
open Arches DiskWords Sweep Comb
variable {r : Road} {i j : Nat}

theorem glyph_run (p q h : Bool) : DiskWords.step p (glyph true p q h) = q := by
  cases p <;> cases q <;> cases h <;> rfl

theorem letters_run (r : Road) (i j : Nat) :
    DiskWords.run (r.dir i) (r.letters i j) = r.dir (i+j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [letters,DiskWords.run_cons,read,glyph_run,ih]
    congr 1
    omega

private theorem compareWalls (p q f g x y : Bool) (t : (q == g) = !(p == f))
    (d : y = if p=q then x else !x) :
    let a := glyph true p q (x == !f)
    let v : Int := if p=f then 1 else -1
    (if x then v else -v) = unit p a - riseOf a ∧
    (if y then v else -v) = unit p a + riseOf a := by
  subst y
  cases p <;> cases q <;> cases f <;> cases g <;> cases x <;> first | contradiction | decide

theorem Circuit.turn_pair (c : r.Circuit) (u : i < r.len) :
    r.spin false i = unit (r.dir i) (r.read i (i+1)) - riseOf (r.read i (i+1)) ∧
    r.spin true i = unit (r.dir i) (r.read i (i+1)) + riseOf (r.read i (i+1)) := by
  have s : Apart (r.wall i false) (r.wall i true) (r.wall (i+1) false) (r.wall (i+1) true) := by
    by_cases b : i+1 < r.len
    · exact c.seam u b (by omega)
    rw [show i+1=r.len by omega,c.lastWall]
    have := c.even
    exact c.seam u c.pos (by omega)
  have p := c.along (a:=false) (b:=true) u u rfl (.inr (by decide))
  have x := c.diff (a:=false) u
  have y := c.diff (a:=true) u
  have a := c.flip u
  have n (z t : Bool) : r.wall i z ≠ r.wall (i+1) t := by
    by_cases b : i+1 < r.len
    · exact fun e => (show i≠i+1 by omega) (c.unique u b e).1
    rw [show i+1=r.len by omega,c.lastWall]
    have := c.even
    exact fun e => (show i≠0 by omega) (c.unique u c.pos e).1
  have m : r.wall i false ≠ r.wall i true := fun e => Bool.false_ne_true (c.unique u u e).2
  have v : r.wall (i+1) false ≠ r.wall (i+1) true := by
    by_cases b : i+1 < r.len
    · exact fun e => Bool.false_ne_true (c.unique b b e).2
    rw [show i+1=r.len by omega,c.lastWall]
    exact fun e => Bool.false_ne_true (c.unique c.pos c.pos e).2
  have d : decide (r.wall i true < r.wall (i+1) true) =
      if r.dir i = r.dir (i+1) then decide (r.wall i false < r.wall (i+1) false)
      else !decide (r.wall i false < r.wall (i+1) false) := by
    have e := n true false
    have f := n false true
    unfold Apart inside at p s
    unfold side face at a
    by_cases l : r.wall i true < r.wall i false <;>
      by_cases b : r.wall (i+1) true < r.wall (i+1) false <;>
      cases h : r.dir i <;> cases z : r.dir (i+1) <;> simp [l,b,h,z] at a <;>
      by_cases m : r.wall i false < r.wall (i+1) false <;> simp [m] <;> omega
  have e := compareWalls _ _ _ _ _ _ a d
  simpa only [spin,read,Board.side,chart,Board.face,face,gt_iff_lt,decide_eq_true_eq] using e

end Morgan.Bank.Road
