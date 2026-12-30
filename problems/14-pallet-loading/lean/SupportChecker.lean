import SupportIntervals
import SupportPeak

/-! A negative certificate consists of two changes of lengths and a
choice of modulus for each. The reader computes the least supporting
walls by Euclidean divisions and intersects two closed integer intervals.
It is complete for failure of the simultaneous modular inequalities. -/

namespace PalletLoading.Support
open AxisChange Lines

variable {W H a b n k l m t X Y A B : ℕ}

private theorem next (hm : 0<m) (X Y : ℕ) :
    bar (X+1) Y m ≤ bar X Y m + Y := by
  by_cases one : m=1
  · simp [bar,one]
  have r := Nat.mod_lt X hm
  have step : (X+1)%m = (X%m+1)%m := by
    rw [Nat.add_mod X 1 m,Nat.mod_eq_of_lt (show 1<m by omega)]
  unfold bar
  rw [step]
  by_cases wrap : X%m+1=m
  · rw [wrap,Nat.mod_self,zero_mul]
    omega
  rw [Nat.mod_eq_of_lt (show X%m+1<m by omega),add_mul,one_mul]
  have y := Nat.mod_le Y m
  have down := Nat.mul_le_mul_right (m-Y%m) (show m-(X%m+1) ≤ m-X%m by omega)
  omega

private theorem grow (hm : 0<m) (x : X≤A) (h : t+bar X Y m ≤ X*Y) :
    t+bar A Y m ≤ A*Y := by
  induction x with
  | refl => exact h
  | @step Z _ ih =>
    have := next hm Z Y
    rw [Nat.succ_mul]
    change t+bar (Z+1) Y m ≤ Z*Y+Y
    omega

/-- Increasing a wall cannot decrease the area left after the modular loss. -/
theorem enlarge (hm : 0<m) (x : X≤A) (y : Y≤B) (h : t+bar X Y m ≤ X*Y) :
    t+bar A B m ≤ A*B := by
  have swap (L R : ℕ) : bar L R m = bar R L m := by simp only [bar,Nat.mul_comm]
  have g := grow hm x h
  rw [swap,mul_comm A Y] at g
  rw [swap,mul_comm A B]
  exact grow hm y g

/-- Map a,b to u,v in the horizontal direction and r,s in the vertical
direction. Either side of each resulting shape may carry the modulus m. -/
structure Probe where
  u : ℕ
  v : ℕ
  r : ℕ
  s : ℕ
  m : ℕ

abbrev Probe.Valid (p : Probe) : Prop :=
  0<p.m ∧ (p.m∣p.v ∨ p.m∣p.r) ∧ (p.m∣p.u ∨ p.m∣p.s)

def Probe.Admits (p : Probe) (W H a b k l : ℕ) : Prop :=
  let X := wall W a b p.u p.v
  let Y := wall H a b p.r p.s
  k*(p.v*p.r)+l*(p.u*p.s)+bar X Y p.m ≤ X*Y

/-- Computing just the two least walls is enough for all larger ones. -/
theorem compatible_iff (ha : 0<a) (hb : 0<b) :
    Compatible W H a b k l ↔ ∀ p : Probe, p.Valid → p.Admits W H a b k l := by
  constructor
  · intro h p hp
    exact h _ _ _ _ _ _ _ hp.1 ((wall_le_iff ha hb).mp le_rfl)
      ((wall_le_iff ha hb).mp le_rfl) hp.2.1 hp.2.2
  · intro h A B u v r s m hm w y hf ht
    exact enlarge hm ((wall_le_iff ha hb).mpr w) ((wall_le_iff ha hb).mpr y)
      (h ⟨u,v,r,s,m⟩ ⟨hm,hf,ht⟩)

def Probe.span (p : Probe) (W H a b n : ℕ) : ℕ × ℕ :=
  let X := wall W a b p.u p.v
  let Y := wall H a b p.r p.s
  interval n (p.v*p.r) (p.u*p.s) (bar X Y p.m) (X*Y)

theorem Probe.span_iff (p : Probe) :
    (p.span W H a b n).1 ≤ k ∧ k ≤ (p.span W H a b n).2 ↔
      k≤n ∧ p.Admits W H a b k (n-k) := interval_iff

/-- Return true exactly when both signatures are legal and there is
no common count. A test with an empty interval can be used twice. -/
def verify (W H a b n : ℕ) (p q : Probe) : Bool :=
  let I := p.span W H a b n
  let J := q.span W H a b n
  decide (0<a ∧ 0<b ∧ p.Valid ∧ q.Valid ∧ min I.2 J.2 < max I.1 J.1)

/-- Exact scope of the reader. Failure of the entire family of modular
tests is equivalent to failure of a pair. This statement bounds the
number of probes, without imposing any bound on their bit lengths. -/
theorem verify_iff (ha : 0<a) (hb : 0<b) :
    (∃ p q, verify W H a b n p q = true) ↔
      ¬∃ k l : ℕ, k+l=n ∧ Compatible W H a b k l := by
  let I (p : Probe) := p.span W H a b n
  constructor
  · rintro ⟨p,q,h⟩ ⟨k,l,e,c⟩
    simp only [verify,decide_eq_true_eq] at h
    have good := (compatible_iff ha hb).mp c
    have fit (z : Probe) (v : z.Valid) : (I z).1 ≤ k ∧ k ≤ (I z).2 := by
      apply z.span_iff.mpr
      rw [show n-k=l by omega]
      exact ⟨by omega,good z v⟩
    obtain ⟨_,_,hp,hq,bad⟩ := h
    have hp' := fit p hp
    have hq' := fit q hq
    change min (I p).2 (I q).2 < max (I p).1 (I q).1 at bad
    omega
  · intro none
    by_contra absent
    have ub (p : Probe) (_ : p.Valid) : (I p).2≤n := by
      dsimp only [I,Probe.span]
      unfold interval
      split_ifs <;> omega
    have pairs (p q : Probe) (hp : p.Valid) (hq : q.Valid) : (I p).1 ≤ (I q).2 := by
      apply le_of_not_gt
      intro bad
      apply absent
      refine ⟨p,q,?_⟩
      simp only [verify,decide_eq_true_eq]
      refine ⟨ha,hb,hp,hq,?_⟩
      change min (I p).2 (I q).2 < max (I p).1 (I q).1
      omega
    obtain ⟨k,hk,ok⟩ := pairwise Probe.Valid I ⟨⟨1,1,1,1,1⟩,by decide⟩ ub pairs
    exact none ⟨k,n-k,by omega,(compatible_iff ha hb).mpr
      (fun p hp => (p.span_iff.mp (ok p hp)).2)⟩

/-- A successful Boolean check excludes a real packing of the requested
size, with no assumptions about either wall or the individual rotations. -/
theorem verify_sound {p q : Probe} (h : verify W H a b n p q = true) :
    ¬RealPacks W H a b n := by
  have valid := h
  simp only [verify,decide_eq_true_eq] at valid
  intro pack
  obtain ⟨o,_,c⟩ := compatible valid.1 valid.2.1 pack
  exact (verify_iff valid.1 valid.2.1).mp ⟨p,q,h⟩ ⟨_,_,split o,c⟩

#print axioms enlarge
#print axioms compatible_iff
#print axioms Probe.span_iff
#print axioms verify_iff
#print axioms verify_sound
end PalletLoading.Support
