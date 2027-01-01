import MarkedRestore

/-! Fixed-width, most-significant-bit-first integers, lists of ranks,
and restoration histories. Correctness includes arbitrary trailing bits,
so neighboring fields do not need delimiters. -/
namespace PalletLoading.Marked.Serial
open List

abbrev Data := List Bool

def digits : ℕ → ℕ → Data
  | 0, _ => []
  | d+1, n => digits d (n/2) ++ [decide (n%2 = 1)]

def parse : ℕ → Data → Option (ℕ × Data)
  | 0, bs => some (0,bs)
  | d+1, bs => do
    let (k,tail) ← parse d bs
    match tail with
    | [] => none
    | x::s => some (2*k+x.toNat,s)

@[simp] theorem digits_length (d n : ℕ) : (digits d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [digits,ih]

variable {d n : ℕ} {xs : List ℕ} {hs : History}

theorem parse_digits (small : n < 2^d) (tail : Data) :
    parse d (digits d n ++ tail) = some (n,tail) := by
  induction d generalizing n tail with
  | zero =>
    rw [pow_zero] at small
    rw [show n = 0 by omega]
    rfl
  | succ d ih =>
    rw [pow_succ] at small
    have half := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 small
    rw [digits,append_assoc,singleton_append,parse,ih half]
    by_cases parity : n%2 = 1
    · simp [parity]
      omega
    · simp [parity]
      omega

def checkSize (d : ℕ) (xs : List ℕ) := ∀ x ∈ xs, x < 2^d

def putAll (d : ℕ) (xs : List ℕ) := xs.flatMap (digits d)

def getAll (d : ℕ) : ℕ → Data → Option (List ℕ × Data)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x,rest) ← parse d bs
    let (v,last) ← getAll d n rest
    pure (x::v,last)

@[simp] theorem putAll_length (d : ℕ) (xs : List ℕ) :
    (putAll d xs).length = xs.length*d := by
  induction xs with
  | nil => simp [putAll]
  | cons x xs ih =>
    change (digits d x ++ putAll d xs).length = _
    rw [length_append,digits_length,ih,length_cons,Nat.succ_mul,add_comm]

theorem getAll_putAll (ok : checkSize d xs) (tail : Data) :
    getAll d xs.length (putAll d xs ++ tail) = some (xs,tail) := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨small,rest⟩ : x < 2^d ∧ checkSize d xs := by simpa [checkSize] using ok
    change getAll d (xs.length+1) ((digits d x ++ putAll d xs) ++ tail) = _
    rw [append_assoc,getAll,parse_digits small]
    simp [ih rest]

def short (d : ℕ) (hs : History) :=
  ∀ p ∈ hs, p.1 < 2^d ∧ p.2 < 2^d

def putPairs (d : ℕ) : History → Data
  | [] => []
  | (r,x)::t => digits d r ++ digits d x ++ putPairs d t

def getPairs (d : ℕ) : ℕ → Data → Option (History × Data)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (r,s) ← parse d bs
    let (x,t) ← parse d s
    let (rs,u) ← getPairs d n t
    pure ((r,x)::rs,u)

@[simp] theorem putPairs_length (d : ℕ) (hs : History) :
    (putPairs d hs).length = 2*hs.length*d := by
  induction hs with
  | nil => simp [putPairs]
  | cons p t ih =>
    rcases p with ⟨r,x⟩
    simp only [putPairs,length_append,digits_length,ih,length_cons,
      Nat.mul_succ,Nat.add_mul,Nat.two_mul]
    omega

theorem getPairs_putPairs (ok : short d hs) (tail : Data) :
    getPairs d hs.length (putPairs d hs ++ tail) = some (hs,tail) := by
  induction hs generalizing tail with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨r,x⟩
    obtain ⟨⟨hr,hx⟩,ht⟩ : (r < 2^d ∧ x < 2^d) ∧ short d t := by
      simpa [short] using ok
    rw [length_cons,putPairs,append_assoc,append_assoc,getPairs,parse_digits hr]
    simp [parse_digits hx,ih ht]

def putLog (d : ℕ) (send : Bool) (hs : History) : Data :=
  if send then digits d hs.length ++ putPairs d hs else []

def getLog (d : ℕ) (send : Bool) (bs : Data) : Option (History × Data) :=
  if send then do
    let (n,t) ← parse d bs
    getPairs d n t
  else some ([],bs)

structure LogFits (d : ℕ) (send : Bool) (hs : History) : Prop where
  size : hs.length < 2^d
  bounded : short d hs
  absent : send = false → hs = []

theorem getLog_putLog {send : Bool} (ok : LogFits d send hs) (tail : Data) :
    getLog d send (putLog d send hs ++ tail) = some (hs,tail) := by
  cases send with
  | false => simp [putLog,getLog,ok.absent rfl]
  | true =>
    simp only [getLog,putLog,if_true,append_assoc,parse_digits ok.size]
    simpa using getPairs_putPairs ok.bounded tail

theorem putLog_length {send : Bool} (ok : LogFits d send hs) :
    (putLog d send hs).length = (send.toNat + 2*hs.length)*d := by
  cases send with
  | false => simp [putLog,ok.absent rfl]
  | true => simp [putLog,Nat.add_mul]

end PalletLoading.Marked.Serial
