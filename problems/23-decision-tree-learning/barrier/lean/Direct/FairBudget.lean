import Direct.FairOmit

/-!
The total number of edge probes for the block rule. One block is
skipped. No assumption on the number of occupied positions is used.
-/
namespace Direct.Omission

def positions : Blocks → ℕ
  | [] => 0
  | a :: l => a.2.length + positions l

/-- The extra term may charge the skipped block in the tail,
even when the scan terminates early in the first block. -/
theorem step (a : Block) (l : Blocks) (i z : ℕ)
    (h : ∀ b, 2*(go i b l).probes + z ≤ positions l + l.length*(i+2)) (s : Bool) :
    2*(go i s (a::l)).probes + z ≤ positions (a::l) + (a::l).length*(i+2) := by
  rw [List.length_cons,positions,Nat.add_mul,one_mul,go]
  have ini := h s
  have c := cost a.2 i s true
  have t := tick_le s true
  by_cases e : a.1 = i
  · rw [if_pos e]
    omega
  rw [if_neg e]
  cases hval : (scan i s true a.2).value with
  | none =>
    simp only [hval]
    omega
  | some b =>
    have r := h b
    simp only [hval,add]
    omega

theorem full_price (l : Blocks) (i : ℕ) (s : Bool) :
    2*(go i s l).probes + 0 ≤ positions l + l.length*(i+2) := by
  induction l generalizing s with
  | nil => simp [go,positions]
  | cons a l ih => exact step a l i 0 ih s

theorem saving (l : Blocks) (a : Block) (ha : a ∈ l) (s : Bool) :
    2*(go a.1 s l).probes + (a.2.length+(a.1+2)) ≤ positions l + l.length*(a.1+2) := by
  induction l generalizing s with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with e | h
    · subst x
      rw [List.length_cons,positions,Nat.add_mul,one_mul,go,if_pos rfl]
      have r := full_price l a.1 s
      omega
    exact step x l _ _ (ih h) s

/-- Here N is the number of positions, M the number of blocks,
and L the length of the omitted block. The result avoids integer
division in the fractional budget N/2 - N/(4M). -/
theorem price_ineq {N M L i u : ℕ} (large : 2*M^3 ≤ N)
    (addr : i < M) (len : N ≤ M*(L+1))
    (paid : 2*u + (L+(i+2)) ≤ N + M*(i+2)) :
    4*M*u + N ≤ 2*M*N := by
  have x : (M-1)*(i+2) ≤ (M-1)*(M+1) :=
    Nat.mul_le_mul_left _ (by omega)
  have a : 2*u + L + 1 ≤ N + M*M := by
    cases M with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one] at x
      nlinarith
  have y := Nat.mul_le_mul_left M a
  nlinarith

theorem price (l : Blocks) (large : 2*l.length^3 ≤ positions l)
    (a : Block) (ha : a ∈ l) (addr : a.1 < l.length)
    (len : positions l ≤ l.length*(a.2.length+1)) (s : Bool) :
    4*l.length*(go a.1 s l).probes + positions l ≤
      2*l.length*positions l :=
  price_ineq large addr len (saving l a ha s)

end Direct.Omission
