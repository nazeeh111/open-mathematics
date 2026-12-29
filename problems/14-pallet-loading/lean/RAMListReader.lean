import RAMQueue

/-! Replacing the finite-set operations by a list reader preserves
the answer, the action count and the maximum for every bit string. -/

namespace PalletLoading.Waste.RAM.Queue
open Word Lines Finset

variable {u : List Cell} {a b n : ℕ}

def step (a b : ℕ) (s : Letter) (q t : List Cell) (p : Box) (n : ℕ) :=
  Trace.row (64*(q.length+1)) [a,b,n,cost s,n-cost s,q.length,t.length,
    p.x,p.y,p.w,p.h,p.x+p.w,p.y+p.h,p.w*p.h,t.length+p.w*p.h]

def read (a b : ℕ) : List Letter → List Cell → ℕ → Bool × Trace
  | [], q, n => (decide (q=[] ∧ n=0), Trace.row (8*(q.length+1)) [q.length,n])
  | _::_, [], n => (false,Trace.row 8 [n,0])
  | s::tail, z::zs, n =>
    let p := tile a b z s
    let t := (z::zs).filter (keep p)
    let bill := step a b s (z::zs) t p n
    if cost s≤n ∧ t.length+p.w*p.h=(z::zs).length then
      let r := read a b tail t (n-cost s)
      (r.1,bill.join r.2)
    else (false,bill)

theorem step_eq (a b : ℕ) (s : Letter) (p : Box) (n : ℕ) (h : u.Pairwise earlier) :
    step a b s u (u.filter (keep p)) p n=
      Scan.row a b s u.toFinset (Quick.remove u.toFinset p) p n := by
  rw [← remove_eq]
  unfold step Scan.row
  rw [count h,count (remove_sorted p h)]

theorem read_eq (a b : ℕ) (w : List Letter) (h : u.Pairwise earlier) (n : ℕ) :
    read a b w u n=Scan.read a b w u.toFinset n := by
  induction w generalizing u n with
  | nil =>
    simp [read,Scan.read,Scan.finalRow,count h]
  | cons s w ih =>
    cases u with
    | nil => simp [read,Scan.read]
    | cons z zs =>
      have pos : (z::zs).toFinset.Nonempty := ⟨z,by simp⟩
      let p := tile a b z s
      let t := (z::zs).filter (keep p)
      have recEq := ih (remove_sorted p h) (n-cost s)
      have num : (Quick.remove (z::zs).toFinset p).card=t.length := by
        rw [← remove_eq,count (remove_sorted p h)]
      rw [read,Scan.read,dif_pos pos,first_unique h pos]
      dsimp only
      rw [show tile a b z s=p from rfl,num,count h,step_eq _ _ _ p _ h,recEq,remove_eq]

def geometry (K : ℕ) (w : List Letter) (Q : Board) : Bool × Trace :=
  if 0<Q.a ∧ 0<Q.b ∧ Q.W*Q.H=Q.n*(Q.a*Q.b)+K ∧ w.length=Q.n+K then
    let q := sheet Q.W Q.H
    let e := read Q.a Q.b w q Q.n
    (e.1,(Scan.header (24+8*(Q.W+Q.H+q.length)) K w.length Q).join e.2)
  else (false,Scan.header 24 K w.length Q)

theorem geometry_eq (K : ℕ) (w : List Letter) (Q : Board) :
    geometry K w Q=Scan.geometry K w Q := by
  rw [geometry,Scan.geometry]
  split
  · dsimp only
    rw [read_eq _ _ _ (sheet_sorted _ _),← count (sheet_sorted _ _),sheet_set]
  · rfl

def choose (K : ℕ) (r : Outcome) : Option (List Letter) → Bool × Trace
  | none => (false,Scan.light K 0)
  | some w =>
    match r with
    | .yes => (decide (w=[]),Scan.light K w.length)
    | .no => (false,Scan.light K w.length)
    | .search Q => geometry K w Q

theorem choose_eq (K : ℕ) (r : Outcome) (v : Option (List Letter)) :
    choose K r v=Scan.choose K r v := by
  cases v with
  | none => rfl
  | some w =>
    cases r with
    | yes => rfl
    | no => rfl
    | search _ => exact geometry_eq _ _ _

def run (A B a b n : ℕ) (code : List Bool) : Bool × Trace :=
  let p := front A B a b n
  let d := Scan.decode code
  let u := choose p.val.2 p.val.1 d.1
  let sizes := Trace.row (8*(code.length+1)) [code.length,2]
  (u.1,(p.trace.join ((d.2.join sizes).join u.2)).addressed)

theorem run_eq (A B a b n : ℕ) (code : List Bool) :
    run A B a b n code=RAM.run A B a b n code := by
  unfold run RAM.run Scan.check
  dsimp only
  rw [choose_eq]

#print axioms read_eq
#print axioms geometry_eq
#print axioms run_eq
end PalletLoading.Waste.RAM.Queue
