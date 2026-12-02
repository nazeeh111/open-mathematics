import GenericWalsh

namespace ExactCharacterTree
open SignParity QuadraticSigns GenericWalsh Walsh136

/-- A leaf specifies an original lag whose nonzero signed contribution is
already forced. A branch checks both values of one original sign coordinate. -/
inductive Tree where
  | leaf (lagIndex : Nat)
  | branch (bit : Nat) (zero one : Tree)

private def aligned (fixed value : Nat) (x : Bits) :=
  ∀ i, fixed.testBit i=true → x i=value.testBit i

private def known (n fixed mask : Nat) :=
  (mask % 2^n &&& fixed) == mask % 2^n

private theorem known_bit (n fixed mask i : Nat) (hi : i<n) (hm : mask.testBit i=true)
    (ok : known n fixed mask=true) : fixed.testBit i=true := by
  have h:=congrArg (fun m : Nat => m.testBit i) (eq_of_beq ok)
  simpa only [Nat.testBit_and,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,hm] using h

private theorem dot_eq_on (n : Nat) (x y : Bits) (m : Nat)
    (h : ∀ i, i<n → m.testBit i=true → x i=y i) : dot x m n=dot y m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,ih (fun i hi => h i (by omega))]
    cases q : m.testBit n
    · rfl
    · simp [h n (by omega) q]

private def estimate (n fixed value : Nat) : List W → Int × Int
  | [] => (0,0)
  | (w,m)::rest =>
    let (center,radius) := estimate n fixed value rest
    if known n fixed m then (center+w*sign (dot value.testBit m n),radius)
    else (center,radius+(w.natAbs:Int))

private theorem bounds (n fixed value : Nat) (x : Bits) (xs : List W)
    (h : aligned fixed value x) :
    let (center,radius) := estimate n fixed value xs
    center-radius ≤ eval n x xs ∧ eval n x xs ≤ center+radius := by
  induction xs with
  | nil => simp [estimate,eval]
  | cons t ts ih =>
    obtain ⟨w,m⟩:=t
    rcases e : estimate n fixed value ts with ⟨c,r⟩
    rw [e] at ih
    have head : eval n x ((w,m)::ts) = w * sign (dot x m n) + eval n x ts := rfl
    rw [estimate,e,head]
    by_cases yes : known n fixed m=true
    · have eq := dot_eq_on n x value.testBit m (fun i hi hm => h i (known_bit n fixed m i hi hm yes))
      simp only [yes,if_true,eq]; dsimp only at ih; omega
    · simp only [yes,if_false]
      cases hb : dot x m n <;> cases w <;> simp [sign] at * <;> omega

private def forced (n fixed value : Nat) (xs : List W) :=
  let (c,r):=estimate n fixed value xs
  decide (r<c ∨ c < -r)

private def checks (n fixed value : Nat) (ls : List (List W)) : Tree → Bool
  | .leaf j =>
    match ls[j]? with
    | none => false
    | some xs => forced n fixed value xs
  | .branch i left right =>
    decide (i<n) && !fixed.testBit i && !value.testBit i &&
    checks n (fixed ||| 2^i) value ls left &&
    checks n (fixed ||| 2^i) (value ||| 2^i) ls right

private theorem impossible (n fixed value : Nat) (ls : List (List W)) (t : Tree) (x : Bits)
    (ha : aligned fixed value x) (he : ∀ w ∈ ls, eval n x w=0)
    (hg : checks n fixed value ls t=true) : False := by
  induction t generalizing fixed value with
  | leaf j =>
    simp only [checks] at hg
    split at hg
    · contradiction
    next xs hx =>
      have hv := he xs (List.mem_of_getElem? hx)
      have hits := bounds n fixed value x xs ha
      unfold forced at hg
      rcases est : estimate n fixed value xs with ⟨c,r⟩
      rw [est] at hg hits
      simp only [decide_eq_true_eq] at hg
      dsimp only at hits
      omega
  | branch i l r il ir =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨⟨_,hf⟩,hv⟩,hl⟩,hr⟩:=hg
    cases hb : x i
    · apply il _ _ _ hl
      intro j hj
      by_cases eq : i=j
      · subst j; simp [hb,hv]
      · simp [Nat.testBit_or,Nat.testBit_two_pow,eq] at hj
        exact ha j hj
    · apply ir _ _ _ hr
      intro j hj
      by_cases eq : i=j
      · subst j; simp [hb,Nat.testBit_or,Nat.testBit_two_pow]
      · simp [Nat.testBit_or,Nat.testBit_two_pow,eq] at hj ⊢
        exact ha j hj

abbrev RowCase := Nat × List Claim

def check (n s t : Nat) (rows : List Source) (cases : List RowCase) (tree : Tree) :=
  let u:=s ^^^ (s &&& t)
  let v:=s &&& t
  cacheOK n u v rows && cases.all (fun (k,cs) => lagOK n u v rows k cs) &&
    checks n 0 0 (cases.map fun c => weights n c.2) tree

theorem excludes (n : Nat) (hn : 1<n) (s t : Nat) (rows : List Source)
    (cases : List RowCase) (tree : Tree) (ok : check n s t rows cases tree=true) :
    MajoritySigns.Excluded n s t := by
  intro x y hx hy hs ht
  apply sparse_transfer n hn s t _ x y hx hy hs ht
  intro bits hc
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  apply impossible n 0 0 _ tree bits (by simp [aligned]) _ ok.2
  intro cs hm
  obtain ⟨⟨k,claims⟩,mem,rfl⟩ := List.mem_map.mp hm
  exact decoded_zero n _ _ rows k claims bits ok.1.1 (ok.1.2 _ mem) hc

#print axioms excludes
end ExactCharacterTree
