import QuadraticSigns

/-! An overfull set of forced negative products excludes a lag.
Derived affine constraints are proved first by degree-two certificates. -/
namespace MajoritySigns
open QuadraticSigns SignParity

abbrev Claim := Nat × List Nat × List Group
abbrev Forced := Nat × List Nat × List Nat

def checkClaim (n u v : Nat) : Claim → Bool := fun (m,second,gs) =>
  claimCertified n u v m second gs

private def xorList : List Nat → Nat
  | [] => 0
  | a::rest => a ^^^ xorList rest

private theorem xor_valid (n : Nat) (x : Bits) (ls : List Nat)
    (h : ∀ m ∈ ls, affineVal n x m=false) : affineVal n x (xorList ls) = false := by
  induction ls with
  | nil => exact affine_zero n x
  | cons m ls ih =>
    rw [xorList,affine_xor,h _ (by simp),ih (fun j hj => h j (by simp [hj]))]; rfl

def checkForced (n u v k : Nat) (claims : List Claim) : Forced → Bool :=
  fun (i,ks,ms) =>
    decide (i+k<n) && ks.all (fun lag => decide (0<lag ∧ lag<n)) &&
    ms.all (fun m => (claims.map Prod.fst).contains m) &&
    decide ((packed n u v ks ^^^ xorList ms) = (2^i ^^^ 2^(i+k) ^^^ 2^n))

def certified (n u v k : Nat) (claims : List Claim) (fs : List Forced) : Bool :=
  let starts := fs.map Prod.fst
  decide (0<k ∧ k<n) && claims.all (checkClaim n u v) &&
    fs.all (checkForced n u v k claims) &&
    decide (((lagEdges n u v k).filter (fun e => starts.contains e.1)).length >
      (lagEdges n u v k).length/2)

def Excluded (n s t : Nat) : Prop :=
  ∀ x y : Golay.Row, Golay.binary n x → Golay.binary n y →
    (∀ i, i<n → s.testBit i = decide (x i=y i)) →
    (∀ i, i<n → t.testBit i = decide (x i=y (n-1-i))) →
    ¬Golay.complementary n x y

theorem exclusion (n : Nat) (hn : 1<n) (s t k : Nat) (cs : List Claim) (fs : List Forced)
    (cert : certified n (s ^^^ (s &&& t)) (s &&& t) k cs fs = true) : Excluded n s t := by
  intro x y hx hy hs ht
  apply sparse_transfer n hn s t _ x y hx hy hs ht
  intro bits hc
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨⟨⟨hlag,hcs⟩,hfs⟩,many⟩ := cert
  apply too_many _ _ _ _ _ bits hlag many _ hc
  intro i hi
  obtain ⟨⟨j,ks,ms⟩,hm,he⟩ := List.mem_map.mp hi
  subst i
  have q := hfs _ hm
  simp only [checkForced,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at q
  obtain ⟨⟨⟨bound,hks⟩,hms⟩,heq⟩ := q
  have extra : ∀ m ∈ ms, affineVal n bits m=false := by
    intro m hm
    obtain ⟨⟨a,ds,gs⟩,ha,rfl⟩ := List.mem_map.mp (hms _ hm)
    exact claim_sound _ _ _ _ _ _ (hcs _ ha) _ hc
  have h := congrArg (affineVal n bits) heq
  rw [affine_xor,packed_valid _ _ _ _ _ hks hc,xor_valid _ _ _ extra,
    affine_disagree _ _ _ (by omega) bound] at h
  simpa using h.symm

/-- Reversing just the second binary row swaps the two agreement masks
and preserves every aperiodic autocorrelation. -/
theorem swap (n s t : Nat) (bad : Excluded n s t) : Excluded n t s := by
  intro x y hx hy hs ht hc
  let r := FromGolay.reflect n y
  have hr (i : Nat) (hi : i<n) : r i=y (n-1-i) := by
    simp only [r,FromGolay.reflect,GolaySelector.intReverse,if_pos (show i≤n-1 by omega)]
  have hb : Golay.binary n r := by
    intro i hi
    rw [hr _ hi]; exact hy _ (by omega)
  apply bad x r hx hb
  · intro i hi; rw [hr _ hi]; exact ht i hi
  · intro i hi; rw [hr _ (by omega),show n-1-(n-1-i)=i by omega]; exact hs i hi
  · intro k hk hk'
    change Golay.corr n k x + Golay.corr n k (FromGolay.reflect n y) = 0
    rw [FromGolay.corr_reflect]; exact hc k hk hk'

#print axioms exclusion
#print axioms swap
end MajoritySigns
