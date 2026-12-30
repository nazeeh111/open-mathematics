import RAMAccount

/-! Binary input fields. The five strings are supplied with their
boundaries and with the low bit first. Padding by leading zeros at
the high end is permitted. A zero numerical field will be rejected.
Each iteration has a single doubling and one addition. -/

namespace PalletLoading.Waste.RAM.Binary

def bit (b : Bool) := if b then 1 else 0

def value : List Bool → ℕ
  | [] => 0
  | b::bs => 2*value bs+bit b

def load : List Bool → ℕ × Trace
  | [] => (0,Trace.row 8 [0])
  | b::bs =>
    let r := load bs
    let y := 2*r.1
    let x := y+bit b
    (x,r.2.join (Trace.row 8 [bit b,y,x]))

theorem bit_bound (b : Bool) : bit b≤1 := by cases b <;> decide

theorem load_spec (v : List Bool) :
    (load v).1=value v ∧ (load v).2.steps=8*(v.length+1) ∧
      (load v).2.peak=value v ∧ Fits v.length (value v) := by
  induction v with
  | nil => exact ⟨rfl,rfl,rfl,nil_fit _⟩
  | cons b bs ih =>
    obtain ⟨x,t,p,u⟩ := ih
    have low := bit_bound b
    let y := 2*(load bs).1
    let z := y+bit b
    change z=2*value bs+bit b ∧ (load bs).2.steps+8=8*(bs.length+1+1) ∧
      max (load bs).2.peak (max (bit b) (max y (max z 0)))=2*value bs+bit b ∧
      Fits (bs.length+1) (2*value bs+bit b)
    unfold z y
    rw [x,t,p]
    unfold Fits at u ⊢
    rw [pow_succ]
    omega

/-- Fixed-width output for the input convention. -/
def encode (x : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (x%2=1) :: encode (x/2) n

theorem length_encode (x d : ℕ) : (encode x d).length=d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [encode,List.length_cons,ih]

theorem value_encode {x d : ℕ} (h : Fits d x) : value (encode x d)=x := by
  induction d generalizing x with
  | zero =>
    have e : x=0 := by unfold Fits at h; rw [pow_zero] at h; omega
    exact e.symm
  | succ d ih =>
    have le : Fits d (x/2) := by unfold Fits at *; rw [pow_succ] at h; omega
    rw [encode,value,ih le,bit]
    split
    · rename_i e
      have := of_decide_eq_true e
      omega
    · rename_i e
      simp only [decide_eq_true_eq] at e
      omega

structure Input where
  W : List Bool
  H : List Bool
  a : List Bool
  b : List Bool
  n : List Bool

def Input.size (x : Input) :=
  x.W.length+x.H.length+x.a.length+x.b.length+x.n.length

def numeral (x : ℕ) := encode x (digits x)
def pack (A B a b n : ℕ) : Input :=
  ⟨numeral A,numeral B,numeral a,numeral b,numeral n⟩

theorem pack_length (A B a b n : ℕ) :
    (pack A B a b n).size=inputBits A B a b n := by
  simp only [Input.size,pack,numeral,length_encode,inputBits]

def values (x : Input) : Board := ⟨value x.W,value x.H,value x.a,value x.b,value x.n⟩

theorem round_trip (A B a b n : ℕ) : values (pack A B a b n)=⟨A,B,a,b,n⟩ := by
  have decode (m : ℕ) : value (numeral m)=m := value_encode (small_digits m)
  simp only [values,pack,decode]

def Positive (q : Board) : Prop :=
  0<q.W ∧ 0<q.H ∧ 0<q.a ∧ 0<q.b ∧ 0<q.n

instance (q : Board) : Decidable (Positive q) := by unfold Positive; infer_instance

def unpack (x : Input) : Board × Trace :=
  let w := load x.W
  let h := load x.H
  let a := load x.a
  let b := load x.b
  let n := load x.n
  let t := (((w.2.join h.2).join a.2).join b.2).join n.2
  (⟨w.1,h.1,a.1,b.1,n.1⟩, t.join (Trace.row 16 [0,1,2]))

theorem unpack_val (x : Input) : (unpack x).1=values x := by
  have h (v : List Bool) := (load_spec v).1
  simp only [unpack,values,h]

theorem unpack_steps (x : Input) : (unpack x).2.steps=8*x.size+56 := by
  have h (v : List Bool) := (load_spec v).2.1
  simp only [unpack,Trace.join,h,Trace.row,Input.size]
  omega

theorem unpack_peak (x : Input) : Fits (x.size+2) (unpack x).2.peak := by
  have h (v : List Bool) (le : v.length≤x.size+2) : Fits (x.size+2) (load v).2.peak := by
    rw [(load_spec v).2.2.1]
    exact (load_spec v).2.2.2.up le
  have little : Fits (x.size+2) (Trace.row 16 [0,1,2]).peak :=
    (show Fits 2 2 by decide).up (by omega)
  unfold unpack
  dsimp only
  refine Trace.join_bound (Trace.join_bound (Trace.join_bound (Trace.join_bound
    (Trace.join_bound (h x.W ?_) (h x.H ?_)) (h x.a ?_)) (h x.b ?_)) (h x.n ?_)) little
  all_goals unfold Input.size; omega

private theorem positive_size (v : List Bool) (p : 0<value v) :
    digits (value v)≤v.length := by
  have positive : 0<v.length := by
    cases v with
    | nil => exact (lt_irrefl 0 p).elim
    | cons _ _ => exact Nat.succ_pos _
  exact (load_spec v).2.2.2.length positive

theorem unpack_length {x : Input} (p : Positive (values x)) :
    let q := values x
    inputBits q.W q.H q.a q.b q.n ≤ x.size := by
  obtain ⟨w,h,a,b,n⟩ := p
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (positive_size x.W w) (positive_size x.H h))
    (positive_size x.a a)) (positive_size x.b b)) (positive_size x.n n)

#print axioms load_spec
#print axioms round_trip
#print axioms unpack_val
#print axioms unpack_steps
#print axioms unpack_peak
#print axioms unpack_length
end PalletLoading.Waste.RAM.Binary
