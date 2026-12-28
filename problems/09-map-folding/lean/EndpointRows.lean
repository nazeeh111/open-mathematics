import EndpointSpin

/-! The two signed row sums determine both the height change and the charge, even for an open path whose initial cut is not constant. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


private theorem orientations (p q f g x y : Bool) (t : (q == g) = !(p == f))
    (d : y = if p=q then x else !x) :
    let a := glyph true p q (x == !f)
    let v : Int := if p=f then 1 else -1
    (if x then v else -v) = unit p a - riseOf a ∧
    (if y then v else -v) = unit p a + riseOf a := by
  subst y
  cases p <;> cases q <;> cases f <;> cases g <;> cases x <;> first | contradiction | decide


theorem Good.second_spin (g : r.Good) (u : i < r.len) :
    r.spin true i = unit (r.dir i) (r.read i (i+1)) + riseOf (r.read i (i+1)) := by
  have l := Nat.le_of_lt u
  have v : i+1 ≤ r.len := u
  have s := g.seam l v (by omega)
  have p := g.along (a:=false) (b:=true) u u rfl (.inr (by decide))
  have n (a b : Bool) := g.ne (a:=a) (b:=b) l v (.inl (by omega))
  have x := n false false
  have y := n true true
  have a := g.flip u
  have m := g.ne (a:=false) (b:=true) l l (.inr (by decide))
  have z := g.ne (a:=false) (b:=true) v v (.inr (by decide))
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
  have e := orientations _ _ _ _ _ _ a d
  simpa only [spin,read,Board.side,chart,Board.face,face,gt_iff_lt,decide_eq_true_eq] using e.2


theorem Good.second_total (g : r.Good) (l : i ≤ r.len) :
    total (r.spin true) i = flow (r.dir 0) (r.letters 0 i) + turn (r.letters 0 i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total_step,ih (by omega),g.second_spin l,letters_split r 0 i 1,flow_app,
      letters_run,turn_app,Nat.zero_add,letters,letters,turn_cons,flow,flow,
      show turn []=0 from rfl]
    omega

theorem Good.both_rows (g : r.Good) (h : r.len%2=1) :
    flow (r.dir 0) r.word - turn r.word = r.closing false + 2 * r.probes false ∧
    flow (r.dir 0) r.word + turn r.word = r.closing true + 2 * r.probes true :=
  ⟨(first_total r r.len).symm.trans (g.spin_endpoints h false),
   (g.second_total (Nat.le_refl r.len)).symm.trans (g.spin_endpoints h true)⟩

#print axioms Good.both_rows
end Morgan.Bank.Road
