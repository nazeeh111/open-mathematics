import CapCell

/-! One linear pass over the doubled boundary supplies the two prefix
sums used by every balance test. Reversed caps use the same array. -/
namespace Morgan.Chart
open DiskWords

structure State where
  pos : Bool
  sum : Int
  deriving Inhabited

def State.advance (a : State) (b : Nat) : State :=
  ⟨DiskWords.step a.pos b,a.sum+unit a.pos b⟩

def status (w : Text) : State := ⟨DiskWords.run true w,flow true w⟩

theorem status_snoc (w : Text) (b : Nat) :
    status (w++[b])=(status w).advance b := by
  simp [State.advance,status,flow_app,DiskWords.run,flow]

def totals (t : Tape) : Nat → Array State
  | 0 => #[⟨true,0⟩]
  | d+1 =>
    let a := totals t d
    a.push (a[d]!.advance (t d))

def balanced (a : Array State) (s : Slice) :=
  a[s.lo]!.sum == a[s.lo+s.len]!.sum

theorem totals_size (t : Tape) (d : Nat) : (totals t d).size=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [totals,ih]

theorem totals_read (t : Tape) (d k : Nat) (h : k≤d) :
    (totals t d)[k]! = status (segment t 0 k) := by
  induction d generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k
    rfl
  | succ d ih =>
    rw [totals]
    have a := totals_size t d
    by_cases l : k≤d
    · rw [getElem!_pos _ _ (by simp [a];omega),Array.getElem_push_lt (h:=by omega)]
      simpa [getElem!_pos (totals t d) k (show k<(totals t d).size by omega)] using ih k l
    have e : k=d+1 := by omega
    subst k
    have f := ih d (Nat.le_refl d)
    rw [getElem!_pos _ _ (by simp [a]),Array.getElem_push,dif_neg (by omega),f]
    rw [segment_cat,segment_one,Nat.zero_add,status_snoc]

theorem reverse_zero (x : Text) :
    flow true x.reverse=0 ↔ flow true x=0 := by
  have a := flow_back x true
  cases h : DiskWords.run true x
  · rw [h] at a
    have b := flow_neg true x.reverse
    change flow false x.reverse= -flow true x.reverse at b
    omega
  rw [h] at a
  rw [a]

theorem lookup_zero (t : Tape) (d : Nat) : Balanced t d (balanced (totals t d)) := by
  intro s h
  unfold Slice.Fits at h
  rw [balanced,totals_read _ _ _ (by omega),totals_read _ _ _ h,beq_iff_eq]
  change flow true (segment t 0 s.lo)=flow true (segment t 0 (s.lo+s.len)) ↔ _
  rw [segment_cat,Nat.zero_add,eq_comm,prefix_zero]
  cases z : s.back <;> simp [Slice.read,z,reverse_zero]

theorem flow_bound (x : Text) (p : Bool) :
    -(x.length:Int)≤flow p x ∧ flow p x≤x.length := by
  induction x generalizing p with
  | nil => simp [flow]
  | cons b x ih =>
    obtain ⟨l,r⟩ := ih (DiskWords.step p b)
    have a : -1≤unit p b ∧ unit p b≤1 := by
      unfold unit Sweep.sign
      (repeat' split) <;> omega
    rw [flow,List.length_cons]
    omega

#print axioms lookup_zero
end Morgan.Chart
