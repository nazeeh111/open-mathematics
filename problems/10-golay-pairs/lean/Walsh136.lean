import MajoritySigns

/-! A sum of signed Boolean characters modulo eight. Each term stores a signed
integer weight and a mask selecting the coordinates of its parity character. -/
namespace Walsh136
open SignParity QuadraticSigns

abbrev W := Int × Nat

def total (xs : List W) : Int := (xs.map Prod.fst).sum
def keep (i : Nat) (xs : List W) : List W := xs.filter fun v => v.2.testBit i
def eval (n : Nat) (x : Bits) (xs : List W) : Int :=
  (xs.map fun v => v.1 * sign (dot x v.2 n)).sum

private theorem step (n : Nat) (x : Bits) (xs : List W) :
    eval (n+1) x xs =
      eval n x xs - (if x n then 2*eval n x (keep n xs) else 0) := by
  induction xs with
  | nil => simp [eval,keep]
  | cons v vs ih =>
    rcases v with ⟨w,m⟩
    cases hb : x n <;> cases ht : m.testBit n <;> cases hv : dot x m n <;>
      simp [eval,keep,dot,hb,ht,hv,sign] at ih ⊢ <;> omega

private theorem zero (x : Bits) (xs : List W) : eval 0 x xs = total xs := by
  simp [eval,total,dot,sign]

private theorem ev2 (n : Nat) (x : Bits) (xs : List W) :
    eval n x xs % 2 = total xs % 2 := by
  induction n with
  | zero => rw [zero]
  | succ n ih => rw [step]; cases x n <;> simp <;> omega

private theorem ev4 (n : Nat) (x : Bits) (xs : List W)
    (h : ∀ j, j<n → total (keep j xs) % 2 = 0) :
    eval n x xs % 4 = total xs % 4 := by
  induction n with
  | zero => rw [zero]
  | succ n ih =>
    have hi := ih (fun j hj => h j (by omega))
    have he := ev2 n x (keep n xs)
    rw [h n (by omega)] at he
    rw [step]; cases x n <;> simp <;> omega

theorem ev8 (n : Nat) (x : Bits) (xs : List W)
    (h4 : ∀ i, i<n → total (keep i xs) % 4 = 0)
    (h2 : ∀ i, i<n → ∀ j, j<i → total (keep j (keep i xs)) % 2 = 0) :
    eval n x xs % 8 = total xs % 8 := by
  induction n with
  | zero => rw [zero]
  | succ n ih =>
    have hi := ih (fun i hi => h4 i (by omega)) (fun i hi => h2 i (by omega))
    have he := ev4 n x (keep n xs) (h2 n (by omega))
    rw [h4 n (by omega)] at he
    rw [step]; cases x n <;> simp <;> omega

private def mark : List W → Nat
  | [] => 0
  | (w,m)::xs => (if w%2=0 then 0 else m) ^^^ mark xs

private theorem mark_ok (i : Nat) (xs : List W) :
    (mark xs).testBit i = decide (total (keep i xs)%2=1) := by
  induction xs with
  | nil => simp [mark,keep,total]
  | cons v xs ih =>
    rcases v with ⟨w,m⟩
    cases hm : m.testBit i <;> by_cases hw : w%2=0 <;>
      have hxo := ih <;>
      simp [mark,keep,total,Nat.testBit_xor,hm,hw] at hxo ⊢ <;>
      first | exact hxo | rw [hxo]; try simp_all; try omega
    all_goals
      change decide (total (keep i xs)%2=1) = !decide ((w+total (keep i xs))%2=1)
      by_cases he : total (keep i xs)%2=1
      · simp [he,show (w+total (keep i xs))%2≠1 by omega]
      · simp [he,show (w+total (keep i xs))%2=1 by omega]

def invariant (n : Nat) (xs : List W) : Bool :=
  decide (total xs %8 ≠ 0) &&
    (List.range n).all fun i =>
      (decide (total (keep i xs) %4 = 0)) &&
      decide (mark (keep i xs) % 2^i = 0)

theorem nonzero (n : Nat) (xs : List W) (hh : invariant n xs = true) (x : Bits) :
    eval n x xs ≠ 0 := by
  simp only [invariant,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hh
  have h2 (i : Nat) (hi : i<n) (j : Nat) (hj : j<i) : total (keep j (keep i xs))%2=0 := by
    have he := congrArg (fun m : Nat => m.testBit j) (hh.2 i hi).2
    simp [Nat.testBit_mod_two_pow,hj,mark_ok] at he
    omega
  have e := ev8 n x xs (fun i hi => (hh.2 i hi).1) h2
  intro he; rw [he] at e; exact hh.1 e.symm

end Walsh136
