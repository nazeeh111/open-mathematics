import RAMBounds

/-! A metered version of the exact extended Euclidean recurrence
used by Nat.xgcdAux. Two consecutive divisions halve the first
positive argument. A coefficient gains at most b+1 bits per step
when the original natural arguments fit in b magnitude bits. -/

namespace PalletLoading.Waste.RAM

theorem count_fit (k : ℕ) : Fits (k+1) k := by
  unfold Fits
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ _ (k+1)]; omega

theorem signed_addend {u v : ℤ} {k : ℕ} (a : Fits k u.natAbs) (b : Fits k v.natAbs) :
    Fits (k+1) (u-v).natAbs := by
  have h := Int.natAbs_add_le u (-v)
  rw [Int.natAbs_neg] at h
  unfold Fits at *
  rw [sub_eq_add_neg,pow_succ]
  omega

namespace Euclid

structure State where
  a : ℕ
  s : ℤ
  t : ℤ
  b : ℕ
  u : ℤ
  v : ℤ

def init (x y : ℕ) : State := ⟨x,1,0,y,0,1⟩
def State.q (r : State) := r.b/r.a
def State.next (r : State) : State :=
  ⟨r.b%r.a,r.u-r.q*r.s,r.v-r.q*r.t,r.a,r.s,r.t⟩
def State.value (r : State) := Nat.xgcdAux r.a r.s r.t r.b r.u r.v
def State.stop (r : State) := (r.b,r.u,r.v)

/-- One record per attempted division. Besides the six registers, the
record includes the counter, quotient, remainder, temporary products,
and differences. A final stopped step is also charged. -/
def State.record (r : State) (fuel : ℕ) := Trace.row 16
  [fuel,r.a,r.s.natAbs,r.t.natAbs,r.b,r.u.natAbs,r.v.natAbs,
   r.q,r.next.a,((r.q:ℤ)*r.s).natAbs,((r.q:ℤ)*r.t).natAbs,
   r.next.s.natAbs,r.next.t.natAbs]

def run : ℕ → State → (ℕ × ℤ × ℤ) × Trace
  | 0, r => (r.stop,r.record 0)
  | f+1, r =>
    if r.a=0 then (r.stop,r.record (f+1))
    else
      let u := run f r.next
      (u.1,(r.record (f+1)).join u.2)

variable {b m f : ℕ} {r : State}

private theorem move (h : 0<r.a) : r.value=r.next.value := Nat.xgcdAux_rec h

private theorem end_value (h : r.a=0) : r.value=r.stop := by
  simp [State.value,State.stop,h]

private theorem half (ha : 0<r.a) (ht : 0<r.next.a) :
    2*r.next.next.a<r.a := by
  let d := r.next.a
  have small : d<r.a := Nat.mod_lt _ ha
  have rem := Nat.mod_lt r.a ht
  have mul := Nat.le_mul_of_pos_right d (Nat.div_pos small.le ht)
  have div := Nat.div_add_mod r.a d
  change 2*(r.a%d)<r.a
  change r.a%d<d at rem
  omega

theorem run_eq (h : Fits f r.a) : (run (2*f) r).1=r.value := by
  induction f generalizing r with
  | zero =>
    have e : r.a=0 := by unfold Fits at h; rw [pow_zero] at h; omega
    rw [mul_zero,run,end_value e]
  | succ f ih =>
    rw [show 2*(f+1)=2*f+1+1 by omega,run]
    split
    · rename_i stop
      exact (end_value stop).symm
    rename_i more
    have ha : 0<r.a := Nat.pos_of_ne_zero more
    rw [move ha]
    dsimp only
    rw [run]
    split
    · rename_i stop
      exact (end_value stop).symm
    rename_i again
    have ht := Nat.pos_of_ne_zero again
    rw [move ht]
    apply ih
    have step := half ha ht
    unfold Fits at *
    rw [pow_succ] at h
    omega

structure Bounded (b m : ℕ) (r : State) : Prop where
  a : Fits b r.a
  b' : Fits b r.b
  s : Fits m r.s.natAbs
  t : Fits m r.t.natAbs
  u : Fits m r.u.natAbs
  v : Fits m r.v.natAbs

theorem Bounded.q (h : Bounded b m r) : Fits b r.q :=
  h.b'.down (Nat.div_le_self _ _)

theorem Bounded.next (h : Bounded b m r) : Bounded b (m+b+1) r.next := by
  have q : Fits b (r.q:ℤ).natAbs := h.q
  refine ⟨h.b'.down (Nat.mod_le _ _),h.a,?_,?_,h.s.up (by omega),h.t.up (by omega)⟩
  · exact signed_addend (h.u.up (by omega : m≤m+b))
      ((q.mul h.s).up (by omega))
  · exact signed_addend (h.v.up (by omega : m≤m+b))
      ((q.mul h.t).up (by omega))

private theorem start_le (m b f : ℕ) :
    m+b+1≤m+(f+1)*(b+2) ∧ f+1≤m+(f+1)*(b+2) := by
  rw [add_mul,one_mul,mul_add]
  omega

theorem Bounded.record (h : Bounded b m r) (f : ℕ) :
    Fits (m+(f+1)*(b+2)) (r.record f).peak := by
  obtain ⟨le,len⟩ := start_le m b f
  have q : Fits b (r.q:ℤ).natAbs := h.q
  refine Trace.row_bound ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨(count_fit f).up len,h.a.up (by omega),h.s.up (by omega),h.t.up (by omega),
    h.b'.up (by omega),h.u.up (by omega),h.v.up (by omega),h.q.up (by omega),
    h.next.a.up (by omega),(q.mul h.s).up (by omega),(q.mul h.t).up (by omega),
    h.next.s.up le,h.next.t.up le⟩

theorem run_space (h : Bounded b m r) (f : ℕ) :
    Fits (m+(f+1)*(b+2)) (run f r).2.peak := by
  induction f generalizing r m with
  | zero => exact h.record 0
  | succ f ih =>
    rw [run]
    split
    · exact h.record _
    · exact Trace.join_bound (h.record _) ((ih h.next).up (by rw [add_mul (f+1) 1]; omega))

theorem run_time (r : State) (f : ℕ) : (run f r).2.steps≤16*(f+1) := by
  induction f generalizing r with
  | zero => exact le_rfl
  | succ f ih =>
    rw [run]
    split
    · change 16≤_
      omega
    · change 16+(run f r.next).2.steps≤_
      have := ih r.next
      omega

def compute (x y : ℕ) := run (2*digits x) (init x y)

theorem value (x y : ℕ) : (compute x y).1=(x.gcd y,x.gcdA y,x.gcdB y) := by
  have u : Fits (digits x) (init x y).a := small_digits x
  rw [compute,run_eq u,State.value,init]
  exact Nat.xgcdAux_val x y

theorem bounds {x y : ℕ} (p : 0<b) (a : Fits b x) (c : Fits b y) :
    (compute x y).2.steps≤64*(b+1) ∧ Fits (cap (b+1)) (compute x y).2.peak := by
  have d := a.length p
  refine ⟨(run_time _ _).trans (by omega),?_⟩
  have start : Bounded b 1 (init x y) := ⟨a,c,one_fit (by decide : 0<1),nil_fit _,nil_fit _,one_fit (by decide : 0<1)⟩
  apply (run_space start (2*digits x)).up
  have lim := Nat.mul_le_mul_right (b+2) (show 2*digits x+1≤2*b+1 by omega)
  unfold cap
  ring_nf at lim ⊢
  omega

#print axioms run_eq
#print axioms run_space
#print axioms value
#print axioms bounds
end Euclid
end PalletLoading.Waste.RAM
