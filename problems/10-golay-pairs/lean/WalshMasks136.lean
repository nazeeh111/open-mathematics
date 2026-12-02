import Walsh136
import PackedParity

namespace WalshMasks136
open SignParity QuadraticSigns Walsh136

abbrev Source := Nat × Nat
abbrev Claim := (Nat × Nat) × Nat × Nat

private def sourceOK (u v : Nat) (r : Source) :=
  decide (0<r.1 ∧ r.1<136) && decide (PackedParity.lag u v r.1 = r.2)

private def xorRows (sel : Nat) : List Source → Nat
  | [] => 0
  | r::rs =>
    (if sel%2=1 then r.2 else 0) ^^^ xorRows (sel/2) rs

private theorem validRows (u v : Nat) (rs : List Source) (sel : Nat) (x : Bits)
    (ok : ∀ r ∈ rs, sourceOK u v r = true)
    (hc : Golay.complementary 136 (sparse u 0 x) (sparse v 0 x)) :
    affineVal 136 x (xorRows sel rs) = false := by
  induction rs generalizing sel with
  | nil => exact affine_zero ..
  | cons r rs ih =>
    have h := ok r (by simp)
    simp only [sourceOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have he := packed_valid 136 u v [r.1] x (by simpa using h.1) hc
    rw [← PackedParity.single_lag_eq,h.2] at he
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

private theorem unitVal (x : Bits) (j : Nat) (hj : j<136) :
    affineVal 136 x (2^j) = x j := by
  change dot (fun i => if i=136 then true else x i) (2^j) 137 = x j
  simp [atomDot,show j<137 by omega,show j≠136 by omega]

private def validClaim (rs : List Source) (c : Claim) : Bool :=
  let (i,j) := c.1
  decide (i<136 ∧ j<136) &&
    decide (xorRows c.2.2 rs = 2^i ^^^ 2^j ^^^ c.2.1)

private theorem edgeForm (u v : Nat) (rs : List Source) (c : Claim) (x : Bits)
    (rowsOK : ∀ r ∈ rs, sourceOK u v r=true) (good : validClaim rs c = true)
    (hc : Golay.complementary 136 (sparse u 0 x) (sparse v 0 x)) :
    affineVal 136 x c.2.1 = (x c.1.1 ^^ x c.1.2) := by
  obtain ⟨⟨i,j⟩,m,q⟩ := c
  simp only [validClaim,Bool.and_eq_true,decide_eq_true_eq] at good
  have h := validRows u v rs q x rowsOK hc
  rw [good.2,affine_xor,affine_xor,unitVal x i good.1.1,unitVal x j good.1.2] at h
  change affineVal 136 x m = (x i ^^ x j)
  cases hi : x i <;> cases hj : x j <;> cases hm : affineVal 136 x m <;> simp_all

private def signedForm (m : Nat) : W := (sign (m.testBit 136),m)

private theorem dot_eq (f g : Bits) (m n : Nat) (h : ∀ i, i<n → f i=g i) :
    dot f m n=dot g m n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,dot,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem formValue (x : Bits) (m : Nat) :
    (signedForm m).1 * sign (dot x (signedForm m).2 136) = sign (affineVal 136 x m) := by
  let f : Bits := fun i => if i=136 then true else x i
  change sign (m.testBit 136)*sign (dot x m 136)=sign (dot f m 137)
  change sign (m.testBit 136)*sign (dot x m 136)=sign (dot f m 136 ^^ (m.testBit 136 && f 136))
  rw [dot_eq f x m 136 (by intro i hi; simp [f,show i≠136 by omega])]
  cases h : m.testBit 136 <;> cases hb : dot x m 136 <;> simp [h,hb,f,sign]

private def edgeSum (x : Bits) (es : List Edge) : Int :=
  (es.map fun e => sign (x e.1)*sign (x e.2)).sum

private theorem typedSum (u v : Nat) (rs : List Source) (cs : List Claim) (x : Bits)
    (rowsOK : ∀ r ∈ rs, sourceOK u v r=true) (good : ∀ c ∈ cs, validClaim rs c=true)
    (hc : Golay.complementary 136 (sparse u 0 x) (sparse v 0 x)) :
    eval 136 x (cs.map fun c => signedForm c.2.1) = edgeSum x (cs.map Prod.fst) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hd := edgeForm u v rs c x rowsOK (good c (by simp)) hc
    have hs := formValue x c.2.1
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

private theorem unweighted (u v : Nat) (ks : List Nat) (x : Bits)
    (valid : ∀ k ∈ ks, 0<k ∧ k<136)
    (hc : Golay.complementary 136 (sparse u 0 x) (sparse v 0 x)) :
    edgeSum x (ks.flatMap (lagEdges 136 u v)) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have q := valid k (by simp)
    rw [List.flatMap_cons,edgeCat,ih (fun j hj => valid j (by simp [hj])),Int.add_zero]
    rw [lagEdges,edgeCat,edgePart,edgePart]
    exact hc k q.1 q.2

def check (s t : Nat) (ks : List Nat) (rs : List Source) (cs : List Claim) : Bool :=
  let u := s ^^^ (s &&& t)
  let v := s &&& t
  ks.all (fun k => decide (0<k ∧ k<136)) &&
    rs.all (sourceOK u v) && cs.all (validClaim rs) &&
    decide (cs.map Prod.fst = ks.flatMap (lagEdges 136 u v)) &&
    invariant 136 (cs.map fun c => signedForm c.2.1)

theorem excludes (s t : Nat) (ks : List Nat) (rs : List Source) (cs : List Claim)
    (ok : check s t ks rs cs = true) : MajoritySigns.Excluded 136 s t := by
  intro x y hx hy hs ht
  apply sparse_transfer 136 (by decide) s t _ x y hx hy hs ht
  intro bits hc
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hks,hrs⟩,hcs⟩,he⟩,hin⟩ := ok
  have v := typedSum _ _ rs cs bits hrs hcs hc
  rw [he,unweighted _ _ _ _ hks hc] at v
  exact nonzero _ _ hin bits v

#print axioms excludes
end WalshMasks136
