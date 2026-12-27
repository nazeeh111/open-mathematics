import CircuitSolution

/-! A shortcut keeps its two endpoint columns. The removed portion
is replaced by one hinge on the same page. -/
namespace Morgan.Bank.Road
open Arches DiskWords

def takeIndex (i j k : Nat) := if k ≤ i then k else j+(k-(i+1))

def clipped (r : Road) (i j : Nat) : Road where
  len := i+1+(r.len-j)
  wall k := r.wall (takeIndex i j k)
  dir k := r.dir (takeIndex i j k)

def bridge (r : Road) (i j : Nat) :=
  Apart (r.wall i false) (r.wall j false) (r.wall i true) (r.wall j true)
def clears (r : Road) (i j k : Nat) :=
  ∀ a b, Apart (r.wall i a) (r.wall j a) (r.wall k b) (r.wall (k+1) b)

structure Clip (r : Road) (i j : Nat) : Prop where
  dist : i+1 < j
  last : j ≤ r.len
  odd : i%2 ≠ j%2
  switch : r.side j = !r.side i
  self : r.bridge i j
  away : ∀ k, k < r.len → k%2 = i%2 → k<i ∨ j≤k → r.clears i j k

variable {r : Road} {i j k m : Nat} {a b : Bool}

theorem Clip.smaller (e : r.Clip i j) :
    0 < (r.clipped i j).len ∧ (r.clipped i j).len < r.len := by
  have := e.dist
  have := e.last
  simp only [clipped]
  omega

theorem Clip.bound (e : r.Clip i j) (l : k ≤ (r.clipped i j).len) :
    takeIndex i j k ≤ r.len := by
  have := e.dist
  have := e.last
  simp only [clipped] at l
  unfold takeIndex; split <;> omega

theorem Clip.strict (e : r.Clip i j) (l : k < m) :
    takeIndex i j k < takeIndex i j m := by
  have := e.dist
  unfold takeIndex; split <;> split <;> omega

theorem Clip.inject (e : r.Clip i j) (l : k ≠ m) : takeIndex i j k ≠ takeIndex i j m := by
  rcases Nat.lt_or_gt_of_ne l with h|h
  · exact Nat.ne_of_lt (e.strict h)
  exact Nat.ne_of_gt (e.strict h)

theorem Clip.plain (e : r.Clip i j) (l : k < (r.clipped i j).len) (u : k ≠ i) :
    takeIndex i j (k+1) = takeIndex i j k+1 ∧ takeIndex i j k < r.len ∧
    (takeIndex i j k)%2=k%2 ∧ (takeIndex i j k < i ∨ j ≤ takeIndex i j k) := by
  have := e.odd
  have := e.dist
  have := e.last
  simp only [clipped] at l
  unfold takeIndex
  split <;> split <;> omega

theorem start_cut (i j : Nat) : takeIndex i j i=i := if_pos (Nat.le_refl _)
theorem end_cut (i j : Nat) : takeIndex i j (i+1)=j := by simp [takeIndex,show ¬i+1≤i by omega]

theorem Clip.along (e : r.Clip i j) (g : r.Good)
    (l : k < (r.clipped i j).len) (u : m < (r.clipped i j).len)
    (p : k%2=m%2) (d : k ≠ m ∨ a ≠ b) :
    Apart ((r.clipped i j).wall k a) ((r.clipped i j).wall (k+1) a)
      ((r.clipped i j).wall m b) ((r.clipped i j).wall (m+1) b) := by
  simp only [clipped]
  by_cases q : k=i
  · subst k
    rw [start_cut,end_cut]
    by_cases z : m=i
    · subst m
      rw [start_cut,end_cut]
      have t : a≠b := d.resolve_left (by simp)
      cases a <;> cases b
      · contradiction
      · exact e.self
      · have := e.dist
        have := e.last
        apply swap e.self <;> apply g.ne <;> first | omega | exact .inr (by decide)
      contradiction
    obtain ⟨x,y,t,w⟩ := e.plain u z
    rw [x]
    exact e.away _ y (t.trans p.symm) w _ _
  obtain ⟨x,y,t,w⟩ := e.plain l q
  rw [x]
  by_cases z : m=i
  · subst m
    rw [start_cut,end_cut]
    have h := e.away _ y (t.trans p) w b a
    have := e.dist
    have := e.last
    have := e.odd
    apply swap h <;> apply g.ne <;> first | omega | exact .inl (by omega)
  obtain ⟨a₁,b₁,c₁,_⟩ := e.plain u z
  rw [a₁]
  exact g.along y b₁ (t.trans (p.trans c₁.symm)) (d.imp_left e.inject)

theorem Clip.good (e : r.Clip i j) (g : r.Good) : (r.clipped i j).Good := by
  constructor
  · intro k m a b l u q
    obtain ⟨w,d⟩ := g.unique (a:=a) (b:=b) (e.bound l) (e.bound u) q
    by_cases h : k=m
    · exact ⟨h,d⟩
    exact (e.inject h w).elim
  · exact fun l u t => g.seam (e.bound l) (e.bound u) (e.inject t)
  · exact fun l u p d => e.along g l u p d
  intro k l
  change r.side (takeIndex i j (k+1)) = !r.side (takeIndex i j k)
  by_cases h : k=i
  · subst k; rw [start_cut,end_cut]; exact e.switch
  obtain ⟨x,y,_⟩ := e.plain l h
  rw [x]; exact g.flip y

theorem Clip.visible (e : r.Clip i j) (v : r.Visible) : (r.clipped i j).Visible := by
  have y : takeIndex i j 0=0 := if_pos (Nat.zero_le _)
  have x : takeIndex i j (r.clipped i j).len = r.len := by
    have := e.last
    simp only [takeIndex,clipped]
    split <;> omega
  have d (k : Nat) (l : 0 < k) (u : k < (r.clipped i j).len) :
      0 < takeIndex i j k ∧ takeIndex i j k < r.len :=
    ⟨y ▸ e.strict l,x ▸ e.strict u⟩
  constructor
  · intro k l u
    change ¬r.contains (takeIndex i j k) (takeIndex i j 0)
    rw [y]
    exact v.left _ (d k l u).1 (d k l u).2
  intro k l u
  change ¬r.contains (takeIndex i j k) (takeIndex i j (r.clipped i j).len)
  rw [x]
  exact v.right _ (d k l u).1 (d k l u).2

end Morgan.Bank.Road
