import FilterDescent

namespace BlockFilterCore
open QuarticBlock FilterLanguage
abbrev History := List Nat

/-- A signed two-row block alphabet and the ordinary finite-field convolution
that selects it. The field modulus appears only in exact integer remainders. -/
structure Scheme where
  width : Nat
  degree : Nat
  prime : Nat
  code : Code

def block (s : Scheme) (a : Letter) : List Nat :=
  let p := signs (digit a)
  (List.range s.width).map fun r =>
    digit (letter (combine p.1 p.2 (s.code.u r) (s.code.v r)))

def tap (s : Scheme) (i : Nat) (p : Int × Int) : Int :=
  (s.code.filter[s.degree-i]?.getD 0 : Int)*p.1 -
    (s.code.root : Int)*(s.code.filter[i]?.getD 0 : Int)*p.2

def signedCoeff (s : Scheme) (h : List (Int × Int)) (d : Int × Int) : Int :=
  ((List.range (s.degree+1)).map fun k => tap s k ((d::h)[k]?.getD (0,0))).sum

/-- Ordinary coefficients of AW*−lambda BW at every split of the original
finite rows, including the degree-many trailing polynomial coefficients. -/
def equation (s : Scheme) (n : Nat) (x y : Golay.Row) : Prop :=
  ∀ h d rest, rowPairs n x y ++ List.replicate s.degree (0,0) = h.reverse ++ d::rest →
    signedCoeff s h d % (s.prime:Int) = 0

private def ok (s : Scheme) (h : History) (a : Nat) := decide (
  ((List.range (s.degree+1)).map fun k => tap s k (signs ((a::h)[k]?.getD 0))).sum %
      (s.prime:Int) = 0)

private def next (s : Scheme) (h : History) (a : Nat) := (a::h).take s.degree

private def walk (s : Scheme) (h : History) : List Nat → Bool
  | [] => true
  | a::xs => ok s h a && walk s (next s h a) xs

private def finish (s : Scheme) (h : History) := walk s h (List.replicate s.degree 0)
private def accept (s : Scheme) (h : History) (w : List Nat) :=
  walk s h (w ++ List.replicate s.degree 0)

private theorem ok_of_coeff (s : Scheme) (p : History) (a : Nat)
    (he : signedCoeff s (p.map signs) (signs a) % (s.prime:Int) = 0) :
    ok s (p.take s.degree) a = true := by
  apply decide_eq_true
  unfold signedCoeff at he
  have eq : (List.range (s.degree+1)).map
      (fun k => tap s k (signs ((a::p.take s.degree)[k]?.getD 0))) =
      (List.range (s.degree+1)).map
      (fun k => tap s k (((signs a)::p.map signs)[k]?.getD (0,0))) := by
    apply List.map_congr_left
    intro k hk
    have h := List.mem_range.mp hk
    rw [←List.take_succ_cons, List.getElem?_take,if_pos h]
    change tap s k (signs ((a::p)[k]?.getD 0)) = tap s k (((a::p).map signs)[k]?.getD (0,0))
    rw [List.getElem?_map]
    cases (a::p)[k]? <;> rfl
  rw [eq]
  exact he

private theorem decoded_rows (n : Nat) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y) :
    ((rowLetters n x y).map digit).map signs = rowPairs n x y := by
  unfold rowLetters rowPairs
  simp only [List.map_map]
  apply List.map_congr_left;intro i hi
  have xi:=hx i (List.mem_range.mp hi)
  have yi:=hy i (List.mem_range.mp hi)
  change signs (digit (letter (x i,y i)))=_
  rcases xi with h1|h1 <;> rcases yi with h2|h2 <;> simp only [h1,h2] <;> decide

private theorem accepts_rows (s : Scheme) (n : Nat) (x y : Golay.Row)
    (hx : Golay.binary n x) (hy : Golay.binary n y) (he : equation s n x y) :
    accept s [] ((rowLetters n x y).map digit) = true := by
  let input := (rowLetters n x y).map digit ++ List.replicate s.degree 0
  have hm : input.map signs = rowPairs n x y ++ List.replicate s.degree (0,0) := by
    simp [input,decoded_rows n x y hx hy,signs]
  have aux (rest p : List Nat) (cut : input = p.reverse ++ rest) :
      walk s (p.take s.degree) rest = true := by
    induction rest generalizing p with
    | nil => rfl
    | cons a xs ih =>
      have cut' := congrArg (List.map signs) cut
      rw [hm,List.map_append,List.map_reverse,List.map_cons] at cut'
      have eq := he (p.map signs) (signs a) (xs.map signs) cut'
      rw [walk,ok_of_coeff s p a eq,Bool.true_and]
      have tail : next s (p.take s.degree) a = (a::p).take s.degree := by
        unfold next
        cases hd : s.degree with
        | zero => rfl
        | succ d => simp [List.take_succ_cons,List.take_take]
      rw [tail]
      apply ih
      simpa using cut
  simpa only [List.take_nil,accept,input] using aux input [] (by simp)

structure Node where
  h : History
  prefixRev : Option (List Nat)
  targets : List Nat

/-- Decode compact literal numbers into true histories and prefixes. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => if x=0 then [] else x%5 :: digits k (x/5)

def node (d w history pref : Nat) (targets : List Nat) : Node :=
  ⟨digits d history, if pref=0 then none else some (digits w (pref-1)), targets⟩

private def linked (s : Scheme) (p : Option (List Nat)) (d : Nat) :
    Option (List Nat) → Bool
  | none => true
  | some nextPrefix => match p with
    | none => false
    | some pre => if nextPrefix.isEmpty then
        allLetters.any (fun a => block s a == (d::pre).reverse)
      else nextPrefix == d::pre

private def stepCheck (s : Scheme) (t : List Node) (r : Node) (a : Letter) :=
  (!ok s r.h (digit a)) || (t[r.targets[a.val]?.getD t.length]?).any
    (fun z => z.h == next s r.h (digit a) && linked s r.prefixRev (digit a) z.prefixRev)

def checked (s : Scheme) (t : List Node) : Bool :=
  (t.head?.any (fun i => i.h.isEmpty && i.prefixRev == some [])) &&
  t.all (fun r => (!finish s r.h || r.prefixRev == some []) &&
     allLetters.all (stepCheck s t r))

private theorem lmem : ∀ a : Letter, a ∈ allLetters := by decide

private theorem decode (s : Scheme) (t : List Node) (ht : checked s t=true)
    (w : List Letter) (r : Node) (hr : r ∈ t) (acc : accept s r.h (w.map digit)=true) :
    ∃ (pre : List Nat) (outer : List Letter), r.prefixRev=some pre ∧ pre.reverse ++ w.map digit=outer.flatMap (block s) := by
  have rules := (Bool.and_eq_true_iff.mp ht).2
  induction w generalizing r with
  | nil =>
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules r hr)).1
    have hf : finish s r.h=true := acc
    have z : r.prefixRev=some [] := by simpa [hf] using h
    exact ⟨[],[],z,rfl⟩
  | cons a w ih =>
    have ha : ok s r.h (digit a)=true ∧ accept s (next s r.h (digit a)) (w.map digit)=true :=
      Bool.and_eq_true_iff.mp acc
    have ck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules r hr)).2 a (lmem a)
    simp only [stepCheck,ha.1,Bool.not_true,Bool.false_or] at ck
    cases hidx : t[r.targets[a.val]?.getD t.length]? with
    | none => simp [hidx] at ck
    | some tar =>
      rw [hidx] at ck
      change (_ && _) = true at ck
      obtain ⟨hstate,link⟩ := Bool.and_eq_true_iff.mp ck
      have state : tar.h=next s r.h (digit a) := beq_iff_eq.mp hstate
      obtain ⟨pre,outer,hpre,eq⟩ := ih tar (List.mem_of_getElem? hidx) (state ▸ ha.2)
      rw [hpre] at link
      cases hp : r.prefixRev with
      | none => simp [linked,hp] at link
      | some old =>
        cases pre with
        | nil =>
          simp [linked,hp,List.any_eq_true] at link
          obtain ⟨b,_,hb⟩ := link
          refine ⟨old,b::outer,rfl,?_⟩
          simp only [List.reverse_nil,List.nil_append] at eq
          rw [List.flatMap_cons,hb,←eq,List.append_assoc]
          rfl
        | cons j js =>
          simp [linked,hp] at link
          have z : j::js = digit a::old := by simp_all
          rw [z] at eq
          exact ⟨old,outer,rfl,by simpa using eq⟩

theorem checked_rows (s : Scheme) (t : List Node) (cert : checked s t=true)
    (n : Nat) (x y : Golay.Row) (hx : Golay.binary n x) (hy : Golay.binary n y)
    (he : equation s n x y) :
    ∃ outer : List Letter, (rowLetters n x y).map digit = outer.flatMap (block s) := by
  have init := (Bool.and_eq_true_iff.mp cert).1
  cases ht : t.head? with
  | none => simp [ht] at init
  | some r =>
    rw [ht] at init
    change (_ && _) = true at init
    obtain ⟨hh,hp⟩ := Bool.and_eq_true_iff.mp init
    have h : r.h=[] := List.isEmpty_iff.mp hh
    have p : r.prefixRev=some [] := beq_iff_eq.mp hp
    have hm : r ∈ t := by
      cases t <;> simp_all
    obtain ⟨pre,outer,hp',eq⟩ := decode s t cert _ r hm (h ▸ accepts_rows s n x y hx hy he)
    have z : pre=[] := Option.some.inj (hp'.symm.trans p)
    exact ⟨outer,by simpa [z] using eq⟩

#print axioms checked_rows
end BlockFilterCore
