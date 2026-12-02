import Walsh136
import GenericPacked

namespace GenericWalsh
open SignParity QuadraticSigns Walsh136

abbrev Source := Nat × Nat
abbrev Claim := (Nat × Nat) × Nat × Nat

private def sourceOK (n u v : Nat) (r : Source) :=
  decide (0<r.1 ∧ r.1<n) && decide (GenericPacked.lag n u v r.1 = r.2)

private def xorRows (sel : Nat) : List Source → Nat
  | [] => 0
  | r::rs =>
    (if sel%2=1 then r.2 else 0) ^^^ xorRows (sel/2) rs

private theorem validRows (n u v : Nat) (rs : List Source) (sel : Nat) (x : Bits)
    (ok : ∀ r ∈ rs, sourceOK n u v r = true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    affineVal n x (xorRows sel rs) = false := by
  induction rs generalizing sel with
  | nil => exact affine_zero ..
  | cons r rs ih =>
    have h := ok r (by simp)
    simp only [sourceOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have he := packed_valid n u v [r.1] x (by simpa using h.1) hc
    rw [← GenericPacked.lag_ok,h.2] at he
    rw [xorRows,affine_xor,ih (sel/2) (fun r hr => ok r (by simp [hr]))]
    split <;> simp [he,affine_zero]

private theorem atomDot (x : Bits) (j n : Nat) :
    dot x (2^j) n = if j<n then x j else false := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,Nat.testBit_two_pow]
    by_cases hj : j=n
    · subst j; simp
    · by_cases hb : j<n
      · simp [hb,hj,show j<n+1 by omega]
      · simp [hb,hj,show ¬j<n+1 by omega]

private theorem unitVal (n : Nat) (x : Bits) (j : Nat) (hj : j<n) :
    affineVal n x (2^j) = x j := by
  change dot (fun i => if i=n then true else x i) (2^j) (n+1) = x j
  simp [atomDot,show j<(n+1) by omega,show j≠n by omega]

private def validClaim (n : Nat) (rs : List Source) (c : Claim) : Bool :=
  let (i,j) := c.1
  decide (i<n ∧ j<n) &&
    decide (xorRows c.2.2 rs = 2^i ^^^ 2^j ^^^ c.2.1)

private theorem edgeForm (n u v : Nat) (rs : List Source) (c : Claim) (x : Bits)
    (rowsOK : ∀ r ∈ rs, sourceOK n u v r=true) (good : validClaim n rs c = true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    affineVal n x c.2.1 = (x c.1.1 ^^ x c.1.2) := by
  obtain ⟨⟨i,j⟩,m,q⟩ := c
  simp only [validClaim,Bool.and_eq_true,decide_eq_true_eq] at good
  have h := validRows n u v rs q x rowsOK hc
  rw [good.2,affine_xor,affine_xor,unitVal n x i good.1.1,unitVal n x j good.1.2] at h
  change affineVal n x m = (x i ^^ x j)
  cases hi : x i <;> cases hj : x j <;> cases hm : affineVal n x m <;> simp_all

private def signedForm (n : Nat) (m : Nat) : W := (sign (m.testBit n),m)

private theorem dot_eq (f g : Bits) (m n : Nat) (h : ∀ i, i<n → f i=g i) :
    dot f m n=dot g m n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,dot,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem formValue (n : Nat) (x : Bits) (m : Nat) :
    (signedForm n m).1 * sign (dot x (signedForm n m).2 n) = sign (affineVal n x m) := by
  let f : Bits := fun i => if i=n then true else x i
  change sign (m.testBit n)*sign (dot x m n)=sign (dot f m (n+1))
  change sign (m.testBit n)*sign (dot x m n)=sign (dot f m n ^^ (m.testBit n && f n))
  rw [dot_eq f x m n (by intro i hi; simp [f,show i≠n by omega])]
  cases h : m.testBit n <;> cases hb : dot x m n <;> simp [h,hb,f,sign]

private def edgeSum (x : Bits) (es : List Edge) : Int :=
  (es.map fun e => sign (x e.1)*sign (x e.2)).sum

private theorem typedSum (n u v : Nat) (rs : List Source) (cs : List Claim) (x : Bits)
    (rowsOK : ∀ r ∈ rs, sourceOK n u v r=true) (good : ∀ c ∈ cs, validClaim n rs c=true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    eval n x (cs.map fun c => signedForm n c.2.1) = edgeSum x (cs.map Prod.fst) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hd := edgeForm n u v rs c x rowsOK (good c (by simp)) hc
    have hs := formValue n x c.2.1
    rw [hd] at hs
    have tail := ih (fun a ha => good a (by simp [ha]))
    unfold eval edgeSum at tail ⊢
    simp only [List.map_cons,List.sum_cons,hs,tail]
    cases x c.1.1 <;> cases x c.1.2 <;> simp [sign]

private theorem edgePart (m k : Nat) (is' : List Nat) (x : Bits) :
    edgeSum x (edges m 0 k is') =
      (is'.map fun i => sparse m 0 x i * sparse m 0 x (i+k)).sum := by
  induction is' with
  | nil => rfl
  | cons i is' ih =>
    cases ha : m.testBit i <;> cases hb : m.testBit (i+k) <;>
      simp [edgeSum,edges,sparse,ha,hb] at ih ⊢ <;> omega

private theorem edgeCat (x : Bits) (a b : List Edge) :
    edgeSum x (a++b) = edgeSum x a + edgeSum x b := by
  induction a with
  | nil => simp [edgeSum]
  | cons e es ih => simp [edgeSum,Int.add_assoc] at ih ⊢; omega

private theorem unweighted (n u v : Nat) (ks : List Nat) (x : Bits)
    (valid : ∀ k ∈ ks, 0<k ∧ k<n)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    edgeSum x (ks.flatMap (lagEdges n u v)) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have q := valid k (by simp)
    rw [List.flatMap_cons,edgeCat,ih (fun j hj => valid j (by simp [hj])),Int.add_zero]
    rw [lagEdges,edgeCat,edgePart,edgePart]
    exact hc k q.1 q.2

def check (n s t : Nat) (ks : List Nat) (rs : List Source) (cs : List Claim) : Bool :=
  let u := s ^^^ (s &&& t)
  let v := s &&& t
  ks.all (fun k => decide (0<k ∧ k<n)) &&
    rs.all (sourceOK n u v) && cs.all (validClaim n rs) &&
    decide (cs.map Prod.fst = ks.flatMap (lagEdges n u v)) &&
    invariant n (cs.map fun c => signedForm n c.2.1)

theorem excludes (n : Nat) (hn : 1<n) (s t : Nat) (ks : List Nat) (rs : List Source) (cs : List Claim)
    (ok : check n s t ks rs cs = true) : MajoritySigns.Excluded n s t := by
  intro x y hx hy hs ht
  apply sparse_transfer n hn s t _ x y hx hy hs ht
  intro bits hc
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hks,hrs⟩,hcs⟩,he⟩,hin⟩ := ok
  have v := typedSum n _ _ rs cs bits hrs hcs hc
  rw [he,unweighted n _ _ _ _ hks hc] at v
  exact nonzero _ _ hin bits v

#print axioms excludes
end GenericWalsh

namespace GenericWalsh
open SignParity QuadraticSigns Walsh136

/-- A cache of affine equations independently verified against original lag rows. -/
def cacheOK (n u v : Nat) (rs : List Source) := rs.all (sourceOK n u v)

/-- A complete labelled list of the sign products at one original lag. -/
def lagOK (n u v : Nat) (rs : List Source) (k : Nat) (cs : List Claim) :=
  decide (0<k ∧ k<n) && cs.all (validClaim n rs) &&
    decide (cs.map Prod.fst = lagEdges n u v k)

def weights (n : Nat) (cs : List Claim) := cs.map fun c => signedForm n c.2.1

theorem decoded_zero (n u v : Nat) (rs : List Source) (k : Nat) (cs : List Claim) (x : Bits)
    (hr : cacheOK n u v rs=true) (he : lagOK n u v rs k cs=true)
    (hc : Golay.complementary n (sparse u 0 x) (sparse v 0 x)) :
    eval n x (weights n cs)=0 := by
  simp only [lagOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at he
  have hsum := typedSum n u v rs cs x (List.all_eq_true.mp hr) he.1.2 hc
  rw [he.2] at hsum
  have hz := unweighted n u v [k] x (by simpa using he.1.1) hc
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hz
  exact hsum.trans hz

end GenericWalsh
