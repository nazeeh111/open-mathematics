import CentralReader

/-! A concrete Boolean verifier with a five-bit length and four
fixed-width unsigned fields per grid. The fields give the lower
left corner and physical dimensions. No field lists single tiles. -/
namespace PalletLoading.Central.Binary
open Lines Grids Finset

variable {W H a b n k : ℕ}

def digits (x : ℕ) := x.log2+1

theorem enough (x : ℕ) : x<2^digits x := by
  rcases Nat.eq_zero_or_pos x with rfl|pos
  · exact Nat.pow_pos (by decide)
  exact (Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _)

structure Grid (W H : ℕ) where
  x : BitVec (digits W)
  y : BitVec (digits H)
  w : BitVec (digits W)
  h : BitVec (digits H)

def Grid.read (p : Grid W H) : Box :=
  ⟨p.x.toNat,p.y.toNat,p.w.toNat,p.h.toNat⟩

def store (W H : ℕ) (p : Box) : Grid W H :=
  ⟨BitVec.ofNat _ p.x, BitVec.ofNat _ p.y, BitVec.ofNat _ p.w, BitVec.ofNat _ p.h⟩

theorem store_read {p : Box} (h : Within W H p) : (store W H p).read=p := by
  unfold Within at h
  have w := enough W
  have t := enough H
  have a : p.x<2^digits W := by omega
  have b : p.y<2^digits H := by omega
  have c : p.w<2^digits W := by omega
  have d : p.h<2^digits H := by omega
  simp [store,Grid.read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]

structure Code (W H : ℕ) where
  size : BitVec 5
  grid : Fin size.toNat → Grid W H

def Code.bits (c : Code W H) := 5+2*c.size.toNat*(digits W+digits H)

def Code.box (c : Code W H) (i : Fin c.size.toNat) := (c.grid i).read

def test (W H a b n : ℕ) (c : Code W H) : Prop :=
  c.size.toNat ≤ 26 ∧
  (∀ i, Aligned a b (c.box i)) ∧
  (∀ i, Within W H (c.box i)) ∧
  (∀ i j, i≠j → Apart (c.box i) (c.box j)) ∧
  n*(a*b) ≤ ∑ i, (c.box i).w * (c.box i).h

instance (W H a b n : ℕ) (c : Code W H) : Decidable (test W H a b n c) := by
  unfold test Aligned Within Apart
  infer_instance

def verify (W H a b n : ℕ) (c : Code W H) := decide (test W H a b n c)

theorem length_bound {c : Code W H} (ok : verify W H a b n c=true) :
    c.bits ≤ 5+52*(digits W+digits H) := by
  have count := (of_decide_eq_true ok : test W H a b n c).1
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2*c.size.toNat≤52)) _

theorem cert {c : Code W H} (ok : verify W H a b n c=true) :
    Cert W H a b 26 (n*(a*b)) := by
  obtain ⟨bound,dir,inside,sep,total⟩ := (of_decide_eq_true ok : test W H a b n c)
  exact ⟨Fin c.size.toNat,inferInstance,c.box,by simpa using bound,dir,inside,sep,total⟩

theorem sound {c : Code W H} (ha : 0<a) (hb : 0<b)
    (ok : verify W H a b n c=true) : RealPacks W H a b n :=
  (cert ok).sound ha hb

theorem encode (layout : Cert W H a b 26 (n*(a*b))) :
    ∃ c : Code W H, verify W H a b n c=true := by
  obtain ⟨I,t,p,card,dir,inside,sep,total⟩ := layout
  let k := BitVec.ofNat 5 (Fintype.card I)
  have low : Fintype.card I<2^5 := by omega
  have eq : Fintype.card I=k.toNat := by
    simp only [k,BitVec.toNat_ofNat,Nat.mod_eq_of_lt low]
  let e : Fin k.toNat ≃ I := (Fintype.equivFinOfCardEq eq).symm
  let code : Code W H := ⟨k,fun i => store W H (p (e i))⟩
  have read (i : Fin k.toNat) : code.box i=p (e i) := store_read (inside (e i))
  refine ⟨code,decide_eq_true ?_⟩
  refine ⟨show k.toNat≤26 by omega,?_,?_,?_,?_⟩
  · intro i
    rw [read]
    exact dir _
  · intro i
    rw [read]
    exact inside _
  · intro i j ne
    rw [read,read]
    exact sep _ _ (e.injective.ne ne)
  · apply total.trans
    exact (Fintype.sum_equiv e (fun i => (code.box i).w * (code.box i).h)
      (fun i => (p i).w * (p i).h) (fun i => by dsimp only; rw [read])).symm.le

#print axioms length_bound
#print axioms cert
#print axioms sound
#print axioms encode
end PalletLoading.Central.Binary
