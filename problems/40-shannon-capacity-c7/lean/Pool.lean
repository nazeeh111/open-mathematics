import Std

/-!
Permutations of ranks in one pool. A rank has role P, role Q or is
unused. At each place draw one of the remaining ranks without replacement.
The sum includes one term per position, even when two ranks have the same
role. The initial list may have any order and any set of unused ranks.
-/
namespace C7.Pool

set_option maxHeartbeats 3000000

inductive Tag where
  | p | q | spare
  deriving DecidableEq, Repr
open Tag

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

/-- Number of interleavings of two lists. -/
def bin : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => bin a (b+1) + bin (a+1) b

theorem fac_pos (i : Nat) : 0 < fac i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i h => exact Nat.mul_pos (Nat.succ_pos _) h

theorem fac_succ (i : Nat) : fac (i+1) = (i+1)*fac i := by rw [fac]

theorem bin_step (i j : Nat) : bin (i+1) (j+1) = bin i (j+1) + bin (i+1) j := by
  rw [bin]

theorem bin_fac (a b : Nat) : bin a b * (fac a * fac b) = fac (a+b) := by
  induction a generalizing b with
  | zero => simp [bin,fac]
  | succ a ha =>
    induction b with
    | zero => simp [bin,fac]
    | succ b ih =>
      rw [bin,Nat.add_mul]
      conv => rhs; rw [show a+1+(b+1) = (a+b+1)+1 by omega,fac,
                         show a+b+1+1 = a+1+(b+1) by omega,Nat.add_mul]
      congr 1
      · rw [show a+b+1 = a+(b+1) by omega,← ha (b+1),fac_succ a]
        ac_rfl
      · rw [show a+b+1 = a+1+b by omega,← ih,fac_succ b]
        ac_rfl

def how (c : Tag) : List Tag → Nat
  | [] => 0
  | x::xs => (if x = c then 1 else 0) + how c xs

theorem how_append (c : Tag) (x y : List Tag) :
    how c (x ++ y) = how c x + how c y := by
  induction x with
  | nil => simp [how]
  | cons u v h => simp [how,h,Nat.add_assoc]

/-- Test W on a rank and the remaining list, summing over all positions
in the last argument. The earlier positions are accumulated in pre. -/
def scan (W : Tag → List Tag → Nat) (pre : List Tag) : List Tag → Nat
  | [] => 0
  | t::ts => W t (pre ++ ts) + scan W (pre ++ [t]) ts

def draw (t : Tag) (W : List Tag → Nat) (l : List Tag) : Nat :=
  scan (fun u r => if u = t then W r else 0) [] l

theorem scan_len (W : Tag → List Tag → Nat) (pre rest : List Tag) (v : Nat)
    (h : ∀ c r, r.length+1 = pre.length+rest.length → W c r = v) :
    scan W pre rest = rest.length*v := by
  induction rest generalizing pre with
  | nil => simp [scan]
  | cons c rest ih =>
    rw [scan,h c _ (by simp [Nat.add_assoc]),ih (pre ++ [c]) (by
      intro a r eq
      apply h
      simp only [List.length_append,List.length_nil,List.length_cons] at *
      omega),List.length_cons,Nat.succ_mul,Nat.add_comm]

def all : Nat → List Tag → Nat
  | 0, _ => 1
  | n+1, l => scan (fun _ r => all n r) [] l

theorem total (n : Nat) (l : List Tag) (len : l.length = n) : all n l = fac n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [all,fac,scan_len _ _ _ (fac n) (by
      intro c r eq
      apply ih
      simp only [List.length_nil] at eq
      omega),len]

def profile (l : List Tag) (a b m : Nat) : Prop :=
  how p l = a ∧ how q l = b ∧ how spare l = m

theorem profile_len (l : List Tag) (a b m : Nat)
    (h : profile l a b m) : l.length = a+b+m := by
  have z : l.length = how p l + how q l + how spare l := by
    clear h
    induction l with
    | nil => rfl
    | cons c tl ih =>
      cases c <;> simp [how] at * <;> omega
  rw [z,h.1,h.2.1,h.2.2]

theorem scan_tag (t : Tag) (W : List Tag → Nat) (pre rest : List Tag) (v : Nat)
    (h : ∀ r, (∀ c, how c (t :: r) = how c (pre ++ rest)) → W r = v) :
    scan (fun u r => if u = t then W r else 0) pre rest = how t rest * v := by
  induction rest generalizing pre with
  | nil => simp [scan,how]
  | cons u xs ih =>
    have pass : ∀ r, (∀ c, how c (t :: r) = how c ((pre ++ [u]) ++ xs)) → W r = v := by
      intro r eq
      apply h
      simpa only [List.append_assoc,List.singleton_append] using eq
    rw [scan,ih _ pass,how,Nat.add_mul]
    by_cases ht : u = t
    · subst u
      have z := h (pre ++ xs) (by intro c; simp only [how,how_append]; omega)
      simp [z]
    · simp [ht]

theorem draw_p (W : List Tag → Nat) (a b m v : Nat)
    (h : ∀ r, profile r a b m → W r = v) (l : List Tag)
    (g : profile l (a+1) b m) : draw p W l = (a+1)*v := by
  unfold draw
  rw [scan_tag _ _ _ _ v (by
    intro r eq
    apply h
    have x := eq p
    have y := eq q
    have z := eq spare
    simp [how,g.1,g.2.1,g.2.2] at x y z
    exact ⟨by omega, y, z⟩),g.1]

theorem draw_q (W : List Tag → Nat) (a b m v : Nat)
    (h : ∀ r, profile r a b m → W r = v) (l : List Tag)
    (g : profile l a (b+1) m) : draw q W l = (b+1)*v := by
  unfold draw
  rw [scan_tag _ _ _ _ v (by
    intro r eq
    apply h
    have x := eq p
    have y := eq q
    have z := eq spare
    simp [how,g.1,g.2.1,g.2.2] at x y z
    exact ⟨x, by omega, z⟩),g.2.1]



/-- Fill the places of one group with precisely i ranks of type p and
j ranks of type q. W counts continuations on the remaining ranks. -/
def group : Nat → Nat → (List Tag → Nat) → List Tag → Nat
  | 0, 0, W => W
  | 0, j+1, W => draw q (group 0 j W)
  | i+1, 0, W => draw p (group i 0 W)
  | i+1, j+1, W => fun l =>
      draw p (group i (j+1) W) l + draw q (group (i+1) j W) l

theorem group_exact (W : List Tag → Nat) (a b m v : Nat)
    (h : ∀ l, profile l a b m → W l = fac a * (fac b * v))
    (i j : Nat) (l : List Tag) (g : profile l (a+i) (b+j) m) :
    group i j W l = bin i j * (fac (a+i) * (fac (b+j) * v)) := by
  induction i generalizing j l with
  | zero =>
    induction j generalizing l with
    | zero => simpa [group,bin] using h l g
    | succ j ih =>
      rw [group,draw_q _ _ _ _ _ ih _ g,← Nat.add_assoc b j 1,fac_succ (b+j),bin,bin]
      ac_rfl
  | succ i pi =>
    induction j generalizing l with
    | zero =>
      rw [group,draw_p _ _ _ _ _ (pi 0) _ g,← Nat.add_assoc a i 1,fac_succ (a+i)]
      have e : bin i 0 = 1 := by cases i <;> simp [bin]
      rw [e,bin]
      ac_rfl
    | succ j qj =>
      simp only [group]
      rw [draw_p _ _ _ _ _ (pi (j+1)) _ g,draw_q _ _ _ _ _ qj _ g,
        bin_step i j,Nat.add_mul (bin i (j+1)) (bin (i+1) j)]
      congr 1
      · rw [← Nat.add_assoc a i 1,fac_succ (a+i)]
        ac_rfl
      · rw [← Nat.add_assoc b j 1,fac_succ (b+j)]
        ac_rfl

abbrev Groups := List (Nat × Nat)
def countP (u : Groups) := (u.map Prod.fst).sum
def countQ (u : Groups) := (u.map Prod.snd).sum
def options (u : Groups) := (u.map fun (i,j) => bin i j).prod

/-- Active places are listed group by group, followed by all spares. -/
def accepted : Groups → List Tag → Nat
  | [], l => if how spare l = l.length then all l.length l else 0
  | (i,j)::t, l => group i j (accepted t) l

theorem count (u : Groups) (l : List Tag) (m : Nat)
    (h : profile l (countP u) (countQ u) m) :
    accepted u l = fac (countP u) * (fac (countQ u) * (options u * fac m)) := by
  induction u generalizing l with
  | nil =>
    have e : l.length = m := by simpa [countP,countQ] using profile_len _ _ _ _ h
    rw [accepted,ite_eq_left (h.2.2.trans e.symm),total l.length _ rfl,e]
    simp [countP,countQ,options,fac]
  | cons v t ih =>
    obtain ⟨i,j⟩ := v
    have a : countP ((i,j)::t) = countP t + i := by simp [countP,Nat.add_comm]
    have b : countQ ((i,j)::t) = countQ t + j := by simp [countQ,Nat.add_comm]
    have d : options ((i,j)::t) = bin i j * options t := by simp [options]
    rw [a,b] at h
    rw [accepted,group_exact _ _ _ _ _ ih i j l h,a,b,d]
    ac_rfl

/-- The matching probability with both binomial denominators cleared.
The result is independent of the locations of the spare ranks. -/
theorem matching (u : Groups) (l : List Tag) (m : Nat)
    (h : profile l (countP u) (countQ u) m) :
    accepted u l * (bin (countP u + countQ u) m * bin (countP u) (countQ u)) =
      all l.length l * options u := by
  rw [count _ _ _ h,total l.length _ rfl,profile_len _ _ _ _ h,
    ← bin_fac (countP u + countQ u) m,← bin_fac (countP u) (countQ u)]
  ac_rfl

#print axioms C7.Pool.bin_fac
#print axioms C7.Pool.total
#print axioms C7.Pool.count
#print axioms C7.Pool.matching

end C7.Pool
