import Obstruction
import Paths

/- The input to this verifier is a fixed sequence of comparisons.
   Only the two candidate final layers are quantified over.
   The least significant bit of w is on wire zero. -/
namespace Boundary

abbrev Circuit := List (Nat × Nat)

def bit (w : Nat) (i : Nat) : Nat := (w >>> i) % 2
def bits (w : Nat) : Word 18 := fun i => bit w i.val

def gate (w : Nat) (p : Nat × Nat) : Nat :=
  if bit w p.1 > bit w p.2 then w ^^^ (1 <<< p.1) ^^^ (1 <<< p.2) else w

def execute (P : Circuit) (w : Nat) : Nat := P.foldl gate w

def completes (P : Circuit) (M N : Layer 18) : Prop :=
  ∀ x : Nat, x < 2^18 → N.run (M.run (bits (execute P x))) = level (zeros (bits x))

structure Seen (P : Circuit) (w k : Nat) : Prop where
  evidence : ∃ x, x < 2^18 ∧ execute P x = w ∧ zeros (bits x) = k

theorem seen {P : Circuit} {w k : Nat} (x : Nat)
    (size : x < 2^18) (value : execute P x = w) (count : zeros (bits x) = k) :
    Seen P w k := ⟨x, size, value, count⟩

theorem Seen.correct {P : Circuit} {w k : Nat} {M N : Layer 18} (u : Seen P w k)
    (h : completes P M N) : N.run (M.run (bits w)) = level k := by
  obtain ⟨x, size, value, count⟩ := u.evidence
  rw [← value, ← count]
  exact h x size

structure Probe (P : Circuit) where
  s : Test 18
  cert : ∀ M N, completes P M N → Solves M N s

def probe {P : Circuit} (k : Nat) (a b : Fin 18) (lo x y hi : Nat)
    (p : 0 < k) (ha : bits x a ≠ bits y a)
    (ht : ∀ i, i ≠ a → i ≠ b → bits x i = bits y i)
    (hx : ∀ i, bits lo i ≤ bits x i) (hy : ∀ i, bits lo i ≤ bits y i)
    (xh : ∀ i, bits x i ≤ bits hi i) (yh : ∀ i, bits y i ≤ bits hi i)
    (u : Seen P lo (k+1)) (v : Seen P x k) (z : Seen P y k) (t : Seen P hi (k-1)) :
    Probe P where
  s := ⟨a, b, k, p, bits lo, bits x, bits y, bits hi, ha, ht, hx, hy, xh, yh⟩
  cert := fun _ _ h => ⟨u.correct h, v.correct h, z.correct h, t.correct h⟩

def turn {P : Circuit} (u : Probe P) (hb : u.s.x u.s.b ≠ u.s.y u.s.b) : Probe P where
  s := ⟨u.s.b, u.s.a, u.s.k, u.s.positive, u.s.bot, u.s.x, u.s.y, u.s.top,
        hb, fun i h₁ h₂ => u.s.same i h₂ h₁, u.s.bx, u.s.by', u.s.xt, u.s.yt⟩
  cert := fun M N h =>
    let r := u.cert M N h
    ⟨r.bot, r.x, r.y, r.top⟩

abbrev Derivation (P : Circuit) := Path (Probe.s (P := P))

theorem closed {P : Circuit} (k : Nat)
    (a : Derivation P (.yes k) (.no k)) (b : Derivation P (.no k) (.yes k))
    (M N : Layer 18) : ¬ completes P M N := by
  intro h
  exact refute k a b M N (fun u => u.cert M N h)

end Boundary
