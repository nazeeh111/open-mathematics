import WindowCuts

/-! A shortest window without a matching. All its indices refer to the
original path. An interval of turns can be discarded at either end.
No hypothesis of visibility is imposed on the smaller intervals. -/
namespace Morgan.Bank.Road
open Arches Comb Sweep DiskWords

variable {r : Road} {i j k n z : Nat} {a b : Bool}


variable {x y h : Nat}

theorem SegmentSupport.ground (r : Road) (l : i ≤ j)
    (d : ∀ k, i ≤ k → k < j → r.straight k → r.dir k = false) :
    r.SegmentSupport i j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero l]; exact .empty _ _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact .empty _ _
    have v : i≤j := by omega
    exact (ih v (fun k q w => d k q (by omega))).join
      (.loose (d j v (Nat.lt_succ_self _))) v (Nat.le_succ _)

theorem SegmentSupport.wrap (l : i<j) (v : r.SegmentSupport (i+1) j)
    (s : r.straight i) (t : r.straight j)
    (f : r.read i (i+1)=r.read j (j+1)) (w : r.level j=r.level i+1)
    (d : energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1))))=0) :
    r.SegmentSupport i (j+1) := by
  have q := (is_pulse r i).mpr s
  have b := (is_pulse r j).mpr t
  rw [SegmentSupport,segment_word r (Nat.le_succ i) (by omega : i+1≤j+1),
    segment_word r l (Nat.le_succ _), show i+1-i=1 by omega,
    show j+1-j=1 by omega,letters,letters,marks,if_pos q,marks,
    letters,letters,marks,if_pos b,marks,List.singleton_append]
  exact Supports.bind q f w d v

/-- This test involves only the endpoint signs, the original
heights and the sum of the intervening charges. -/
def UsableEnds (r : Road) (i j : Nat) :=
  (r.dir i=false ∧ r.dir j=false) ∨
  (r.read i (i+1)=r.read j (j+1) ∧ r.level j=r.level i+1 ∧
    energy (marks (r.level (i+1)) (r.letters (i+1) (j-(i+1))))=0)

theorem UsableEnds.apply (e : r.UsableEnds i j) (l : i<j)
    (s : r.straight i) (t : r.straight j)
    (a : r.SegmentSupport (i+1) j) : r.SegmentSupport i (j+1) := by
  rcases e with ⟨v,w⟩|⟨f,w,d⟩
  · exact ((SegmentSupport.loose (fun _ => v)).join a (Nat.le_succ _) l).join
      (.loose (fun _ => w)) (Nat.le_of_lt l) (Nat.le_succ _)
  exact a.wrap l s t f w d

/-- A smallest failure within a fixed order. -/
structure Stuck (r : Road) (i j : Nat) : Prop extends Raised r i j where
  fails : ¬r.SegmentSupport i (j+1)
  shorter : ∀ x y, y-x < j-i → r.Raised x y → r.SegmentSupport x (y+1)

theorem Residual.smallest_window (d : r.Residual) : ∃ i j, r.Stuck i j := by
  let F := fun n => ∃ i j, j-i=n ∧ r.Raised i j ∧ ¬r.SegmentSupport i (j+1)
  have h : ∃ n, F n := by
    refine ⟨_,0,r.len-1,rfl,d.toCore.full_window,?_⟩
    rw [Nat.sub_add_cancel d.ends.1]
    exact d.no_segments
  obtain ⟨n,⟨i,j,rfl,w,b⟩,m⟩ := pick_first F h
  refine ⟨i,j,w,b,?_⟩
  intro x y l u
  exact Classical.byContradiction fun f => m _ l ⟨x,y,rfl,u,f⟩

theorem Stuck.positive (s : r.Stuck i j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ r.straight k ∧ r.dir k=true := by
  have o := s.order
  apply Classical.byContradiction
  intro no
  apply s.fails
  apply SegmentSupport.ground r (by omega)
  intro k l u t
  cases v : r.dir k
  · rfl
  exact False.elim (no ⟨k,l,by omega,t,v⟩)

theorem Stuck.lt (s : r.Stuck i j) (a : r.Active) : i<j := by
  have l := s.order
  by_cases h : i=j
  · subst j
    obtain ⟨k,x,y,t,f⟩ := s.positive
    have e : k=i := by omega
    subst k
    have w := s.equal i (Nat.le_refl _) (Nat.le_refl _) t
    rw [wind,crossing,if_neg (Nat.lt_irrefl _),wind,crossing,
      if_pos (Nat.lt_succ_self i),total_step,signal_off (no_self r i),
      (a i s.bound t).2,if_pos f,Int.add_zero,Int.sub_neg,
      Int.mul_add] at w
    have m : r.paint i = 1 ∨ r.paint i = -1 := by
      unfold paint orientWall
      split <;> split <;> decide
    have b := nonzero_weight r i
    rcases m with m|m <;> simp only [m,Int.one_mul,Int.neg_mul] at w <;> omega
  omega

#print axioms Residual.smallest_window
#print axioms Stuck.lt
end Morgan.Bank.Road
