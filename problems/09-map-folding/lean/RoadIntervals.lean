import RoadSplice

/-! Two interval types for reducing the exterior problem. -/
namespace Morgan.Bank.Road
open Sweep DiskWords Comb

def Reaches (r : Road) := r.base 0 + turn r.word = r.base r.len
def Through (r : Road) := if r.dir r.len then Upper r.passage else Upper r.capEnd

def Peak (r : Road) := ∀ k, 0 < k → k < r.len → r.maximal k →
  r.dir k = true ∧ (r.front k).grade = 2

def PeakPaths := ∀ r : Road, r.Good → r.Visible → 1 < r.len →
  r.dir r.len = false → r.grade=2 → r.Peak → Upper r.capEnd

def Exteriors (r : Road) := r.Visible → 0 < r.len → r.Reaches → r.Through
def OuterLeaf (r : Road) := r.root 0 → r.leaf r.len → r.dir r.len=true → Upper r.passage

variable {r : Road} {k : Nat}

theorem reaches_grade : r.Reaches ↔ r.grade = 2*r.base r.len := by
  unfold Reaches grade
  omega

theorem tiny (m : r.len ≤ 1) (q : r.Reaches) : r.Through := by
  have c (a : Nat) (s : a<2) : Upper [a] := .mark .nil s
  have b (a : Nat) (s : a<2) : Upper [2,a,3] := .after .nil (.skip .leaf s)
  have d : Upper [2,3] := .after .nil .leaf
  rcases (show r.len=0 ∨ r.len=1 by omega) with h|h
  · cases u : r.dir 0 <;> simp [Through,capEnd,passage,pad,word,letters,h,u,Upper.nil,d]
  simp only [Reaches,base,word,letters,h,read] at q
  simp only [Through,capEnd,passage,pad,word,letters,h,read]
  generalize (decide (r.wall 0 false < r.wall 1 false) == !r.face 0) = a at q ⊢
  revert q
  cases r.dir 0 <;> cases r.dir 1 <;> cases a <;>
    simp [turn,glyph,riseOf] <;>
    first
    | exact d
    | exact b 0 (by decide)
    | exact b 1 (by decide)
    | exact c 0 (by decide)
    | exact c 1 (by decide)

theorem joinThrough (l : k ≤ r.len) (a : (r.front k).Through)
    (b : (r.rest k).Through) : r.Through := by
  have p : r.passage = (r.front k).passage ++ (r.rest k).word := by
    rw [passage,splice l,← List.append_assoc]; rfl
  have e : (r.rest k).dir (r.rest k).len = r.dir r.len := by
    change r.dir (k+(r.len-k)) = _
    rw [Nat.add_sub_of_le l]
  unfold Through at b ⊢
  rw [e] at b
  split
  next h =>
    rw [if_pos h] at b
    exact joinOpen l b a
  next h =>
    rw [if_neg h] at b
    rw [capEnd,p,List.append_assoc]
    change (if r.dir k then Upper (r.front k).passage else Upper (r.front k).capEnd) at a
    cases t : r.dir k with
    | true =>
      rw [if_pos t] at a
      exact a.join (by simpa [capEnd,passage,pad,rest,t] using b)
    | false =>
      rw [if_neg (by rw [t]; decide)] at a
      have q : Upper (2::((r.rest k).word++[3])) := by
        simpa [capEnd,passage,pad,rest,t] using b
      exact (a.join q).peel (by simpa [capEnd] using (Erase.rc (x:=[])).pad (r.front k).passage ((r.rest k).word++[3]))

theorem from_leaf (g : r.Good) (v : r.Visible) (q : r.grade=0) (m : 1 < r.len)
    (ih : ∀ s : Road, s.len < r.len → s.Good → s.OuterLeaf)
    (t : r.dir r.len=true) : r.Through := by
  obtain ⟨k,l,u,e⟩ := g.interior_leaf v m
  have p := g.polarity v l u e q
  have a : (r.front k).leaf (r.front k).len :=
    fun _ h => e _ (Nat.le_trans h (Nat.le_of_lt u))
  have b : (r.retreat k).leaf (r.retreat k).len := by
    intro i _ h
    change r.contains (r.len-(r.len-k)) (r.len-i) at h
    rw [Nat.sub_sub_self (Nat.le_of_lt u)] at h
    exact e _ (Nat.sub_le _ _) h
  have d : (r.retreat k).dir (r.retreat k).len = true := by
    change r.dir (r.len-(r.len-k)) = _
    rwa [Nat.sub_sub_self (Nat.le_of_lt u)]
  have y := ih (r.front k) u (g.front (Nat.le_of_lt u)) (v.start u) a p
  have z := ih (r.retreat k) (by change r.len-k < r.len; omega)
    (g.retreat (Nat.le_of_lt u)) (v.finish l (by omega)) b d
  have n : (r.retreat k).pad 0 = [] := if_pos (by change r.dir (r.len-0)=_; simpa)
  rw [passage,n,List.nil_append] at z
  rw [Through,if_pos t,passage,g.split (Nat.le_of_lt u),← List.append_assoc]
  exact y.join z.rev

end Morgan.Bank.Road
