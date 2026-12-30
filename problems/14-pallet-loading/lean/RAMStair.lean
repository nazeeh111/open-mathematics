import RAMStable
import RAMEuclid

/-! Account for the accelerated Farey search. A row records every
product, dividend, divisor, quotient and updated coordinate. Charging
both directions handles the reflected step independently of which
comparison succeeds. -/

namespace PalletLoading.Waste.RAM

instance : Width Gap := ⟨fun z =>
  max (max z.l.natAbs z.q.natAbs) (max z.h.natAbs z.r.natAbs)⟩

namespace Stair
variable {N A a : ℤ} {z : Gap} {b f : ℕ}

def trial (N A a : ℤ) (z : Gap) : Trace :=
  let x := z.left A a
  let y := z.right A a
  let k := Gap.run N A a z
  Trace.row 28 [N.natAbs,A.natAbs,a.natAbs,z.l.natAbs,z.q.natAbs,z.h.natAbs,z.r.natAbs,
    (A*z.q).natAbs,(a*z.l).natAbs,(a*z.h).natAbs,(A*z.r).natAbs,x.natAbs,y.natAbs,
    (x-1).natAbs,((x-1)/y).natAbs,(N-z.q).natAbs,((N-z.q)/z.r).natAbs,k.natAbs,
    (k*z.h).natAbs,(k*z.r).natAbs,(z.l+k*z.h).natAbs,(z.q+k*z.r).natAbs]

def check (N A a : ℤ) (f : ℕ) (z : Gap) :=
  ((Trace.row 8 [f,(z.q+z.r).natAbs]).join (trial N A a z)).join
    (trial N (-A) a z.mirror)

def loop (N A a : ℤ) : ℕ → Gap → Gap × Trace
  | 0,z => (z,check N A a 0 z)
  | f+1,z =>
    if N<z.q+z.r then (z,check N A a (f+1) z)
    else
      let u := loop N A a f (Gap.step N A a z)
      (u.1,(check N A a (f+1) z).join u.2)

theorem loop_val (f : ℕ) (z : Gap) :
    (loop N A a f z).1=Gap.search N A a f z := by
  induction f generalizing z with
  | zero => rfl
  | succ f ih =>
    rw [loop,Gap.search]
    split
    · rfl
    · exact ih _

theorem loop_stable (s : Stable N A a z) (f : ℕ) :
    Stable N A a (loop N A a f z).1 := by
  induction f generalizing z with
  | zero => exact s
  | succ f ih =>
    rw [loop]
    split
    · exact s
    · exact ih (s.step (by omega))

theorem loop_time (N A a : ℤ) (z : Gap) (f : ℕ) :
    (loop N A a f z).2.steps≤64*(f+1) := by
  induction f generalizing z with
  | zero => exact le_rfl
  | succ f ih =>
    rw [loop]
    split
    · change 64≤_
      omega
    · change 64+(loop N A a f (Gap.step N A a z)).2.steps≤_
      have step := ih (Gap.step N A a z)
      omega

structure Narrow (b : ℕ) (N A a : ℤ) : Prop where
  pos : 0<b
  top : Fits b N.natAbs
  inv : Fits b A.natAbs
  arg : Fits b a.natAbs

theorem trial_peak (h : Narrow b N A a) (s : Stable N A a z) :
    Fits (16*(b+1)) (trial N A a z).peak := by
  obtain ⟨l,q,t,r⟩ := s.bounds h.top h.pos
  have uq := h.inv.mul q
  have ul := h.arg.mul l
  have vt := h.arg.mul t
  have vr := h.inv.mul r
  have x : Fits (b+b+(b+b)+1) (z.left A a).natAbs := uq.sub ul
  have y : Fits (b+b+(b+b)+1) (z.right A a).natAbs := vt.sub vr
  have one : Fits 1 (1:ℤ).natAbs := by decide
  have xm := x.sub one
  have xq := xm.div y
  have nr := h.top.sub q
  have nv := nr.div r
  have k : Fits (8*b+5) (Gap.run N A a z).natAbs := by
    unfold Gap.run
    rcases le_total ((z.left A a-1)/z.right A a) ((N-z.q)/z.r) with e|e
    · rw [min_eq_left e]
      exact xq.up (by omega)
    · rw [min_eq_right e]
      exact nv.up (by omega)
  have kt := k.mul t
  have kr := k.mul r
  refine Trace.row_bound ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨h.top.up (by omega),h.inv.up (by omega),h.arg.up (by omega),
    l.up (by omega),q.up (by omega),t.up (by omega),r.up (by omega),
    uq.up (by omega),ul.up (by omega),vt.up (by omega),vr.up (by omega),
    x.up (by omega),y.up (by omega),xm.up (by omega),xq.up (by omega),
    nr.up (by omega),nv.up (by omega),k.up (by omega),kt.up (by omega),
    kr.up (by omega),(l.add kt).up (by omega),(q.add kr).up (by omega)⟩

theorem check_peak (h : Narrow b N A a) (s : Stable N A a z) (hf : f≤2*b) :
    Fits (16*(b+1)) (check N A a f z).peak := by
  have g : Narrow b N (-A) a := ⟨h.pos,h.top,by rw [Int.natAbs_neg]; exact h.inv,h.arg⟩
  refine Trace.join_bound (Trace.join_bound ?_ (trial_peak h s)) (trial_peak g s.flip)
  obtain ⟨_,q,_,r⟩ := s.bounds h.top h.pos
  refine Trace.row_bound ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨(count_fit f).up (by omega),(q.add r).up (by omega)⟩

theorem loop_peak (h : Narrow b N A a) (s : Stable N A a z) (hf : f≤2*b) :
    Fits (16*(b+1)) (loop N A a f z).2.peak := by
  induction f generalizing z with
  | zero => exact check_peak h s hf
  | succ f ih =>
    rw [loop]
    split
    · exact check_peak h s hf
    · exact Trace.join_bound (check_peak h s hf) (ih (s.step (by omega)) (by omega))

def compute (K a : ℕ) (A : ℤ) : Gap × Trace :=
  let f := 2*digits a
  let head := Trace.row 12 [K,a,A.natAbs,2*K,a.log2,digits a,f,1]
  if a≤2*K then (⟨0,0,0,0⟩,head) else
    let u := loop (2*K) A a f ⟨0,1,1,1⟩
    (u.1,head.join u.2)

theorem compute_val (K a b : ℕ) :
    (compute K a (inv a b)).1=Gap.find K a b := by
  unfold compute Gap.find
  dsimp only
  split
  · rfl
  · exact loop_val _ _

theorem compute_bounds {K a : ℕ} (p : 0<b) (hk : Fits b K) (ha : Fits b a)
    (hv : Fits b A.natAbs) (valid : 2*K<a → 0≤A ∧ A≤a) :
    let u := compute K a A
    Fits (b+1) (mag u.1) ∧ u.2.steps≤256*(b+1) ∧ Fits (cap (b+1)) u.2.peak := by
  have d := ha.length p
  have high : Fits (b+1) (2*K) := by
    unfold Fits at hk ⊢
    rw [pow_succ]
    omega
  have res : 16*(b+1+1)≤cap (b+1) := by unfold cap; ring_nf; omega
  have start : Fits (cap (b+1)) (Trace.row 12 [K,a,A.natAbs,2*K,a.log2,digits a,2*digits a,1]).peak := by
    refine Trace.row_bound ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    have z : a.log2+1≤b := d
    exact ⟨hk.up (by omega),ha.up (by omega),hv.up (by omega),high.up (by omega),
      (count_fit _).up (by omega),(count_fit _).up (by omega),(count_fit _).up (by omega),
      one_fit (by omega)⟩
  unfold compute
  dsimp only
  split
  · exact ⟨nil_fit _,by change 12≤_; omega,start⟩
  rename_i large
  obtain ⟨lo,hi⟩ := valid (by omega)
  have s := Stable.seed (2*(K:ℤ)) lo hi
  have top : Fits (b+1) (2*(K:ℤ)).natAbs := by
    rw [Int.natAbs_mul]
    exact high
  have input : Narrow (b+1) (2*(K:ℤ)) A a :=
    ⟨by omega,top,hv.up (by omega),ha.up (by omega)⟩
  have e := (loop_stable s (2*digits a)).bounds top input.pos
  refine ⟨max_lt (max_lt e.1 e.2.1) (max_lt e.2.2.1 e.2.2.2),?_,
    Trace.join_bound start ((loop_peak input s (by omega)).up res)⟩
  change 12 + (loop (2*(K:ℤ)) A a (2*digits a) ⟨0,1,1,1⟩).2.steps≤_
  have time := loop_time (2*(K:ℤ)) A a ⟨0,1,1,1⟩ (2*digits a)
  omega

#print axioms loop_val
#print axioms trial_peak
#print axioms compute_val
#print axioms compute_bounds
end Stair
end PalletLoading.Waste.RAM
