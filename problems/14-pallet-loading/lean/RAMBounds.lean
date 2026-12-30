import KernelScans

/-! A logarithmic-cost register model. A trace records its number
of elementary actions and the largest absolute value occurring in
those actions. The bit charge is quadratic in the maximum signed
word length per action. Registers for a fixed expression carry a
bound on the width of their output and on both resources. -/

namespace PalletLoading.Waste.RAM

structure Trace where
  steps : ℕ
  peak : ℕ
  deriving Repr

def Trace.join (s t : Trace) : Trace := ⟨s.steps+t.steps,max s.peak t.peak⟩
def Trace.row (steps : ℕ) (xs : List ℕ) : Trace := ⟨steps,xs.foldr max 0⟩

def Trace.bits (s : Trace) := digits s.peak + 1
def Trace.charge (s : Trace) := s.steps*s.bits^2

abbrev Fits (k x : ℕ) := x<2^k

variable {i j m n x y : ℕ} {u v : ℤ}

theorem pow_mono (h : i≤j) : (2:ℕ)^i≤2^j := Nat.pow_le_pow_right (by decide) h

theorem Fits.up (h : Fits i x) (le : i≤j) : Fits j x := h.trans_le (pow_mono le)

theorem Fits.down (h : Fits i x) (le : y≤x) : Fits i y := le.trans_lt h

theorem nil_fit (i : ℕ) : Fits i 0 := Nat.pow_pos (by decide)

theorem one_fit (h : 0<i) : Fits i 1 :=
  show 1<2^i from (by decide : 1<(2:ℕ)^1).trans_le (pow_mono h)

theorem Fits.plus (a : Fits i x) (b : Fits j y) : Fits (i+j+1) (x+y) := by
  have r := a.up (show i≤i+j by omega)
  have s := b.up (show j≤i+j by omega)
  unfold Fits at *
  rw [pow_succ]
  omega

theorem Fits.times (a : Fits i x) (b : Fits j y) : Fits (i+j) (x*y) := by
  unfold Fits at *
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ a.le).trans_lt (Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide)))

theorem Fits.sub (a : Fits i u.natAbs) (b : Fits j v.natAbs) :
    Fits (i+j+1) (u-v).natAbs := by
  refine (a.plus b).down ?_
  rw [sub_eq_add_neg]
  simpa only [Int.natAbs_neg] using Int.natAbs_add_le u (-v)

theorem Fits.add (a : Fits i u.natAbs) (b : Fits j v.natAbs) :
    Fits (i+j+1) (u+v).natAbs := (a.plus b).down (Int.natAbs_add_le _ _)

theorem Fits.mul (a : Fits i u.natAbs) (b : Fits j v.natAbs) :
    Fits (i+j) (u*v).natAbs := by rw [Int.natAbs_mul]; exact a.times b

theorem abs_mod (u v : ℤ) (hv : v≠0) : (u%v).natAbs < v.natAbs := by
  have pos := Int.emod_nonneg u hv
  have small := Int.emod_lt_abs u hv
  rw [← Int.natCast_natAbs] at small
  omega

theorem abs_div (u v : ℤ) : (u/v).natAbs≤u.natAbs+v.natAbs := by
  by_cases hv : v=0
  · simp [hv]
  have eq : (u/v)*v = u-u%v := by rw [Int.emod_def]; ring
  have h : (u/v).natAbs≤((u/v)*v).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [eq,sub_eq_add_neg] at h
  have t := h.trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_neg] at t
  have := abs_mod u v hv
  omega

theorem Fits.div (a : Fits i u.natAbs) (b : Fits j v.natAbs) :
    Fits (i+j+1) (u/v).natAbs := (a.plus b).down (abs_div u v)

theorem Fits.mod (a : Fits i u.natAbs) (b : Fits j v.natAbs) :
    Fits (i+j+1) (u%v).natAbs := by
  by_cases e : v=0
  · rw [e,Int.emod_zero]
    exact a.up (by omega)
  exact (b.down (abs_mod _ _ e).le).up (by omega)

theorem small_digits (x : ℕ) : Fits (digits x) x := by
  rcases Nat.eq_zero_or_pos x with e|h
  · rw [e]
    exact nil_fit _
  exact (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)

theorem Fits.length (h : Fits i x) (pos : 0<i) : digits x≤i := by
  rcases Nat.eq_zero_or_pos x with e|g
  · rw [e,digits,Nat.log2_zero]
    exact pos
  exact (Nat.log2_lt g.ne').mpr h

theorem Trace.row_bound {xs : List ℕ} {t : ℕ} (h : ∀ z∈xs, Fits i z) :
    Fits i (Trace.row t xs).peak := by
  unfold row
  dsimp only
  induction xs with
  | nil => exact nil_fit _
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    exact max_lt h.1 (ih h.2)

theorem Trace.join_bound {s t : Trace} (a : Fits i s.peak) (b : Fits i t.peak) :
    Fits i (s.join t).peak := max_lt a b

def cap (k : ℕ) := 512*k^2

theorem cap_mono (le : i≤j) : cap i≤cap j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

theorem cap_big (i : ℕ) : i≤cap i := by
  unfold cap
  rcases Nat.eq_zero_or_pos i with e|h
  · rw [e]; exact Nat.zero_le _
  have v : i^1≤i^2 := Nat.pow_le_pow_right h (by decide)
  rw [pow_one] at v
  omega

theorem cap_join (i j : ℕ) : cap i+cap j≤cap (i+j) := by
  unfold cap
  ring_nf
  omega

theorem cap_more (i : ℕ) : cap i+256*(i+1)+1≤cap (i+1) := by
  unfold cap
  ring_nf
  omega

class Width (α : Type) where
  mag : α → ℕ

export Width (mag)

instance : Width ℕ := ⟨id⟩
instance : Width ℤ := ⟨Int.natAbs⟩
instance : Width Bool := ⟨fun x => if x then 1 else 0⟩
instance {α β : Type} [Width α] [Width β] : Width (α × β) :=
  ⟨fun p => max (mag p.1) (mag p.2)⟩

/-- k is an upper bound on the live result's magnitude bits. The
trace also includes scratch space and the cost of its dependencies. -/
structure Reg (α : Type) [Width α] (k : ℕ) where
  val : α
  trace : Trace
  pos : 0<k
  out : Fits k (mag val)
  time : trace.steps≤cap k
  space : Fits (cap k) trace.peak

variable {α β : Type} [Width α] [Width β]

def Reg.input (x : α) (p : 0<i) (h : Fits i (mag x)) : Reg α i :=
  ⟨x,⟨1,mag x⟩,p,h,(show 1≤i from p).trans (cap_big _),h.up (cap_big _)⟩

def Reg.widen (r : Reg α i) (h : i≤j) : Reg α j :=
  ⟨r.val,r.trace,r.pos.trans_le h,r.out.up h,r.time.trans (cap_mono h),r.space.up (cap_mono h)⟩

def Reg.pair (x : Reg α i) (y : Reg β j) : Reg (α × β) (i+j) :=
  ⟨(x.val,y.val),x.trace.join y.trace,by have := x.pos; omega,
    max_lt (x.out.up (by omega : i≤i+j)) (y.out.up (by omega : j≤i+j)),
    (Nat.add_le_add x.time y.time).trans (cap_join _ _),
    Trace.join_bound (x.space.up (cap_mono (by omega))) (y.space.up (cap_mono (by omega)))⟩

def Reg.block (r : Reg α i) (y : β) (t : Trace)
    (out : Fits (i+1) (mag y))
    (time : t.steps≤256*(i+1)) (space : Fits (cap (i+1)) t.peak) : Reg β (i+1) where
  val := y
  trace := (r.trace.join t).join ⟨1,mag y⟩
  pos := Nat.succ_pos _
  out := out
  time := (Nat.add_le_add_right (Nat.add_le_add r.time time) _).trans (cap_more _)
  space := Trace.join_bound
    (Trace.join_bound (r.space.up (cap_mono (by omega))) space)
    (out.up (cap_big _))

def Reg.op (r : Reg α i) (y : β) (bound : Fits (i+1) (mag y)) : Reg β (i+1) :=
  r.block y ⟨0,0⟩ bound (Nat.zero_le _) (nil_fit _)

#print axioms Reg.block
#print axioms Reg.pair
#print axioms abs_div
end PalletLoading.Waste.RAM
