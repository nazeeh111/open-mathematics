import RAMVerifier

/- Independent strengthening of the coefficient bit bound. The product
   of the maximum coefficient and maximum remainder at most doubles. -/
namespace PalletLoading.Waste.RAM.Sharp
open Euclid

private def d (r : State) := max 1 (max r.a r.b)
private def M (r : State) := max 1 (max (max r.s.natAbs r.t.natAbs)
                                      (max r.u.natAbs r.v.natAbs))
private def P (r : State) := M r * d r

private theorem dp (r : State) : d r ≤ P r :=
  Nat.le_mul_of_pos_left _ (by unfold M; omega)

private theorem mp (r : State) : M r ≤ P r :=
  Nat.le_mul_of_pos_right _ (by unfold d; omega)

private theorem mul (r : State) (x : ℤ) (h : x.natAbs ≤ M r) :
    ((r.q:ℤ)*x).natAbs ≤ M r * r.q := by
  rw [Int.natAbs_mul, mul_comm]
  exact Nat.mul_le_mul_right _ h

private theorem delta (r : State) (x y : ℤ) (hx : x.natAbs ≤ M r) (hy : y.natAbs ≤ M r) :
    (x-r.q*y).natAbs ≤ M r + M r*r.q := by
  rw [sub_eq_add_neg]
  have h := Int.natAbs_add_le x (-((r.q:ℤ)*y))
  rw [Int.natAbs_neg] at h
  exact h.trans (Nat.add_le_add hx (mul r _ hy))

private theorem advance (r : State) (ha : 0<r.a) : P r.next ≤ 2*P r := by
  have dn : d r.next=r.a := by
    have h := Nat.mod_lt r.b ha
    simp only [d,State.next]
    omega
  have ma : M r.next ≤ M r + M r*r.q := by
    have s : r.next.s.natAbs ≤ M r + M r*r.q :=
      delta r _ _ (by unfold M; omega) (by unfold M; omega)
    have t : r.next.t.natAbs ≤ M r + M r*r.q :=
      delta r _ _ (by unfold M; omega) (by unfold M; omega)
    have u : r.next.u.natAbs ≤ M r := by change r.s.natAbs≤_; unfold M; omega
    have v : r.next.v.natAbs ≤ M r := by change r.t.natAbs≤_; unfold M; omega
    have low : 1≤M r := by unfold M; omega
    exact max_le (low.trans (Nat.le_add_right _ _)) (max_le (max_le s t)
      (max_le (u.trans (Nat.le_add_right _ _)) (v.trans (Nat.le_add_right _ _))))
  have count : r.a+r.q*r.a ≤ 2*d r := by
    have q : r.q*r.a≤r.b := Nat.div_mul_le_self _ _
    unfold d
    omega
  unfold P
  rw [dn]
  calc
    _ ≤ (M r + M r*r.q)*r.a := Nat.mul_le_mul_right _ ma
    _ = M r*(r.a+r.q*r.a) := by ring
    _ ≤ M r*(2*d r) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

private theorem record (r : State) (f : ℕ) :
    (r.record f).peak ≤ max f (2*P r) := by
  have l := dp r
  have h := mp r
  have q : r.q ≤ d r := (Nat.div_le_self _ _).trans (by unfold d; omega)
  have k : M r*r.q ≤ P r := Nat.mul_le_mul_left _ q
  have rem : r.next.a ≤ d r := (Nat.mod_le _ _).trans (by unfold d; omega)
  have s : r.next.s.natAbs ≤ M r + M r*r.q :=
    delta r _ _ (by unfold M; omega) (by unfold M; omega)
  have t : r.next.t.natAbs ≤ M r + M r*r.q :=
    delta r _ _ (by unfold M; omega) (by unfold M; omega)
  have ps := mul r r.s (by unfold M; omega)
  have pt := mul r r.t (by unfold M; omega)
  have hd : r.a ≤ d r ∧ r.b ≤ d r := by unfold d; omega
  have hc : r.s.natAbs ≤ M r ∧ r.t.natAbs ≤ M r ∧
      r.u.natAbs ≤ M r ∧ r.v.natAbs ≤ M r := by unfold M; omega
  simp only [State.record,Trace.row,List.foldr_cons,List.foldr_nil,max_le_iff]
  omega

private theorem peak (r : State) (f : ℕ) : (Euclid.run f r).2.peak ≤ max f (2^(f+1)*P r) := by
  induction f generalizing r with
  | zero => exact record r 0
  | succ f ih =>
    have row : (r.record (f+1)).peak ≤ max (f+1) (2^(f+1+1)*P r) :=
      (record r _).trans (max_le_max le_rfl
        (Nat.mul_le_mul_right _ (pow_mono (show 1≤f+1+1 by omega))))
    rw [Euclid.run]
    split
    · exact row
    · rename_i nonzero
      have bound : 2^(f+1)*P r.next ≤ 2^(f+1+1)*P r := by
        rw [pow_succ _ (f+1),mul_assoc]
        exact Nat.mul_le_mul_left _ (advance r (Nat.pos_of_ne_zero nonzero))
      exact max_le row ((ih r.next).trans (max_le_max (Nat.le_succ _) bound))

theorem euclid {x y b : ℕ} (pos : 0<b) (hx : Fits b x) (hy : Fits b y) :
    Fits (4*b+3) (compute x y).2.peak := by
  have d0 : Fits b (P (init x y)) := by
    have e : M (init x y)=1 := by change max 1 (max (max 1 0) (max 0 1)) = 1; decide
    rw [P,e,one_mul]
    exact max_lt (one_fit pos) (max_lt hx hy)
  have f := hx.length pos
  refine (peak (init x y) (2*digits x)).trans_lt (max_lt ?_ ?_)
  · exact (count_fit _).up (by omega)
  · have i : Fits (2*digits x+2) (2^(2*digits x+1)) := by
      unfold Fits
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact (i.times d0).up (by omega)

#print axioms euclid
end PalletLoading.Waste.RAM.Sharp

/- Read the arithmetic grammar as a proof that each scratch value lies
   within a linear multiple of the expression index. -/
namespace PalletLoading.Waste.RAM.Sharp

private theorem stair {K a b : ℕ} {A : ℤ} (p : 0<b) (hk : Fits b K) (ha : Fits b a)
    (hv : Fits b A.natAbs) (valid : 2*K<a → 0≤A ∧ A≤a) :
    Fits (32*(b+1)) (Stair.compute K a A).2.peak := by
  have d := ha.length p
  have high : Fits (b+1) (2*K) := by
    unfold Fits at hk ⊢
    rw [pow_succ]
    omega
  have start : Fits (32*(b+1)) (Trace.row 12 [K,a,A.natAbs,2*K,a.log2,digits a,2*digits a,1]).peak := by
    refine Trace.row_bound ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    have z : a.log2+1≤b := d
    exact ⟨hk.up (by omega),ha.up (by omega),hv.up (by omega),high.up (by omega),
      (count_fit _).up (by omega),(count_fit _).up (by omega),(count_fit _).up (by omega),
      one_fit (by omega)⟩
  unfold Stair.compute
  dsimp only
  split
  · exact start
  rename_i large
  obtain ⟨lo,hi⟩ := valid (by omega)
  have s := Stair.Stable.seed (2*(K:ℤ)) lo hi
  have top : Fits (b+1) (2*(K:ℤ)).natAbs := by
    rw [Int.natAbs_mul]
    exact high
  have input : Stair.Narrow (b+1) (2*(K:ℤ)) A a :=
    ⟨by omega,top,hv.up (by omega),ha.up (by omega)⟩
  exact Trace.join_bound start ((Stair.loop_peak input s (by omega)).up (by omega))

variable {α β : Type} [Width α] [Width β] {i j : ℕ}

def Fast (x : Reg α i) : Prop := Fits (32*i) x.trace.peak

theorem Fast.input (x : α) (p : 0<i) (h : Fits i (mag x)) :
    Fast (Reg.input x p h) := h.up (by omega)

theorem Fast.widened {x : Reg α i} (hx : Fast x) (p : i≤j) :
    Fast (x.widen p) := Fits.up hx (by omega)

theorem Fast.pair {x : Reg α i} {y : Reg β j} (hx : Fast x) (hy : Fast y) :
    Fast (x.pair y) :=
  Trace.join_bound (Fits.up hx (by omega)) (Fits.up hy (by omega))

theorem Fast.write {x : Reg α i} (hx : Fast x) (y : β) (h : Fits (i+1) (mag y)) :
    Fast (x.op y h) :=
  Trace.join_bound (Trace.join_bound (Fits.up hx (by omega)) (nil_fit _)) (h.up (by omega))

theorem Fast.field {x : Reg α i} (hx : Fast x) (y : β) (h : mag y ≤ mag x.val) :
    Fast (x.field y h) := hx.write _ _

private theorem extra {x : Reg α i} (hx : Fast x) (t : Trace)
    (ht : Fits (32*(i+1)) t.peak) (y : β) (out : Fits (i+1) (mag y)) :
    Fits (32*(i+1)) (max (max x.trace.peak t.peak) (mag y)) :=
  max_lt (max_lt (Fits.up hx (by omega)) ht) (out.up (by omega))

private theorem cost (x : N i) (y : N j) :
    Fits (32*(i+j+1)) (Euclid.compute x.val y.val).2.peak := by
  have p := x.pos
  exact (euclid (by omega : 0<i+j)
    (x.out.up (by omega : i≤i+j)) (y.out.up (by omega : j≤i+j))).up (by omega)

theorem Fast.gcd {x : N i} {y : N j} (hx : Fast x) (hy : Fast y) :
    Fast (x.gcd y) := extra (hx.pair hy) _ (cost x y) (x.gcd y).val (x.gcd y).out

theorem Fast.inverse {x : N i} {y : N j} (hx : Fast x) (hy : Fast y) :
    Fast (x.inverse y) := extra (hx.pair hy) _ (cost x y) (x.inverse y).val (x.inverse y).out

theorem Fast.interval {K : N i} {x y : N j} (hk : Fast K) (hx : Fast x) (hy : Fast y) :
    Fast (Reg.interval K x y) := by
  let A := x.inverse y
  let r := (K.pair x).pair A
  have p : 0<i+j+(j+j+1) := r.pos
  have valid : 2*K.val<x.val → 0≤A.val ∧ A.val≤x.val := by
    intro gt
    have pos : 0<(x.val:ℤ) := by omega
    rw [show A.val=inv x.val y.val from Reg.inverse_val _ _]
    exact ⟨Int.emod_nonneg _ pos.ne',(Int.emod_lt_of_pos _ pos).le⟩
  have ht := stair (K:=K.val) (a:=x.val) (A:=A.val) p
    (K.out.up (by omega)) (x.out.up (by omega)) (A.out.up (by omega)) valid
  exact extra ((hk.pair hx).pair (hx.inverse hy)) _ ht (Reg.interval K x y).val (Reg.interval K x y).out

theorem small {α : Type} [Width α] {i : Index} {x : Family α i}
    (fixed : Fixed x) (p : Board) : Fast (x p) := by
  induction fixed with
  | input =>
    let h (x : ℕ) : Fast (number x) := Fast.input _ _ _
    exact ((((h p.W).pair (h p.H)).pair ((h p.a).pair (h p.b))).pair (h p.n)).field _ _
      |>.widened _
  | literal n g => exact Fast.input _ _ _
  | yes => exact Fast.input _ _ _
  | no => exact Fast.input _ _ _
  | cast _ _ ih => exact ih.widened _
  | pair _ _ dx dy => exact dx.pair dy
  | select _ _ _ g dx dy => exact ((g.pair dx).pair dy).write _ _
  | board _ _ _ _ _ x y a b n => exact (((x.pair y).pair (a.pair b)).pair n).field _ _
  | target _ _ _ _ c d u v => exact ((c.pair d).pair (u.pair v)).field _ _
  | interval _ _ _ k x y => exact k.interval x y
  | W _ ih => exact ih.field _ _
  | H _ ih => exact ih.field _ _
  | a _ ih => exact ih.field _ _
  | b _ ih => exact ih.field _ _
  | n _ ih => exact ih.field _ _
  | c _ ih => exact ih.field _ _
  | d _ ih => exact ih.field _ _
  | C _ ih => exact ih.field _ _
  | D _ ih => exact ih.field _ _
  | L _ ih => exact ih.field _ _
  | Q _ ih => exact ih.field _ _
  | U _ ih => exact ih.field _ _
  | V _ ih => exact ih.field _ _
  | search _ ih => exact ih.field _ _
  | toInt _ ih => exact ih.write _ _
  | unsigned _ ih => exact ih.write _ _
  | plus _ _ dx dy => exact (dx.pair dy).write _ _
  | minus _ _ dx dy => exact (dx.pair dy).write _ _
  | mul _ _ dx dy => exact (dx.pair dy).write _ _
  | div _ _ dx dy => exact (dx.pair dy).write _ _
  | modulo _ _ dx dy => exact (dx.pair dy).write _ _
  | lo _ _ dx dy => exact (dx.pair dy).write _ _
  | hi _ _ dx dy => exact (dx.pair dy).write _ _
  | leN _ _ dx dy => exact (dx.pair dy).write _ _
  | ltN _ _ dx dy => exact (dx.pair dy).write _ _
  | eqN _ _ dx dy => exact (dx.pair dy).write _ _
  | addZ _ _ dx dy => exact (dx.pair dy).write _ _
  | subZ _ _ dx dy => exact (dx.pair dy).write _ _
  | mulZ _ _ dx dy => exact (dx.pair dy).write _ _
  | divZ _ _ dx dy => exact (dx.pair dy).write _ _
  | modZ _ _ dx dy => exact (dx.pair dy).write _ _
  | both _ _ dx dy => exact (dx.pair dy).write _ _
  | either _ _ dx dy => exact (dx.pair dy).write _ _
  | gcd _ _ dx dy => exact dx.gcd dy
  | inverse _ _ dx dy => exact dx.inverse dy

theorem front_peak (A B a b n : ℕ) :
    Fits (32*rank (inputBits A B a b n)) (front A B a b n).trace.peak := by
  have h := small uniform ⟨A,B,a,b,n⟩
  exact Fits.up h (Nat.mul_le_mul_left _ (by unfold rank; dsimp only; omega))

#print axioms small
#print axioms front_peak
end PalletLoading.Waste.RAM.Sharp

/- Degree six in the combined bit length for the same charged verifier. -/
namespace PalletLoading.Waste.RAM.Sharp

private def stepsFactor := 4096*(512*400000000000^2+1)^2
def factor := stepsFactor*(65*200000000000)^2

private theorem step_width (x : Binary.Input) (v : List Bool) :
    Fits (64*rank (x.size+v.length)) (Binary.verify x v).2.steps := by
  let j := x.size+v.length+1
  have c : Fits 39 400000000000 := by decide
  have p := c.times (count_fit j)
  have u := ((show Fits 10 512 by decide).times (p.times p)).plus (show Fits 1 1 by decide)
  have e := (show Fits 13 4096 by decide).times (u.times u)
  have h := (Audit.bounds x v).1
  unfold j at e
  simp only [pow_two] at h
  exact (e.down h).up (by unfold rank; omega)

private theorem pass_width (A B a b n : ℕ) (v : List Bool) :
    Fits (64*rank (inputBits A B a b n+v.length)) (run A B a b n v).2.peak ∨
      (run A B a b n v).2.peak=(run A B a b n v).2.steps := by
  let l := inputBits A B a b n
  let k := rank (l+v.length)
  have pre : rank l ≤ k := rank_mono (Nat.le_add_right _ _)
  have sub : v.length+1≤k :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans (rank_le _)
  have p := front_peak A B a b n
  have raw := (front_limit A B a b n).2.2
  have post := Scan.check_peak (code:=v) (by omega : 0<k) (raw.1.up pre)
    (raw.2.up pre) ((count_fit _).up sub)
  unfold run
  dsimp only
  rw [front_val]
  unfold Trace.addressed
  dsimp only
  rcases le_total ((front A B a b n).trace.join
    (Scan.check (parameter A B a b n) (kernel A B a b n) v).2).steps
    ((front A B a b n).trace.join
    (Scan.check (parameter A B a b n) (kernel A B a b n) v).2).peak with le|le
  · left
    rw [max_eq_right le]
    exact Trace.join_bound (p.up (by change 32*rank l≤64*k; omega))
      (post.up (by change 8*(k+1)≤64*k; omega))
  · exact Or.inr (max_eq_left le)

theorem width (x : Binary.Input) (v : List Bool) :
    (Binary.verify x v).2.bits ≤ (65*200000000000)*(x.size+v.length+1) := by
  let k := rank (x.size+v.length)
  have pos : x.size+v.length+1≤k := rank_le _
  have steps := step_width x v
  have load := (Binary.unpack_peak x).up (by omega : x.size+2≤64*k)
  have mag : Fits (64*k) (Binary.verify x v).2.peak := by
    unfold Binary.verify at steps ⊢
    dsimp only at steps ⊢
    rw [Binary.unpack_val] at steps ⊢
    split at steps
    · rename_i ok
      rw [if_pos ok,Queue.run_eq]
      rw [Queue.run_eq] at steps
      let p := Binary.values x
      have le : rank (inputBits p.W p.H p.a p.b p.n+v.length) ≤ k :=
        rank_mono (Nat.add_le_add_right (Binary.unpack_length ok) _)
      have h : Fits (64*k) (run p.W p.H p.a p.b p.n v).2.peak := by
        rcases pass_width p.W p.H p.a p.b p.n v with z|e
        · exact z.up (by omega)
        rw [e]
        exact Fits.down steps (Nat.le_add_left _ _)
      exact max_lt steps (Trace.join_bound load h)
    · rename_i bad
      rw [if_neg bad]
      exact max_lt steps load
  have size := mag.length (by omega)
  rw [mul_assoc]
  change digits _ + 1 ≤ 65*k
  omega

theorem charge (x : Binary.Input) (v : List Bool) :
    (Binary.verify x v).2.charge ≤ factor*(x.size+v.length+1)^6 := by
  let j := x.size+v.length+1
  have e : 512*(400000000000*j)^2+1≤(512*400000000000^2+1)*j^2 := by
    rw [mul_pow,← mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.pow_pos (by unfold j; omega : 0<j)) _
  have h := (Audit.bounds x v).1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2))
  exact (Nat.mul_le_mul h (Nat.pow_le_pow_left (width x v) 2)).trans
    (le_of_eq (by unfold factor stepsFactor j; ring))

#print axioms width
#print axioms charge
end PalletLoading.Waste.RAM.Sharp
