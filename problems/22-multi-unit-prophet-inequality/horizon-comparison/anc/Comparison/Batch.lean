import Prophet58.ChannelYoung
import Prophet58.ChannelSound

/-! Check a whole polygon of prices with a single comparison of packed
integers. The row size and the number of prices are independent. Each
copy of a row is multiplied by one coefficient, with enough zero digits
between coefficients to prevent unwanted products. -/
namespace Prophet58.Support.Batch
open Channel Channel.Form

def pack (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a + radix^n * pack n as

def peak (f : ℕ × ℕ → ℕ) : Prices → ℕ
  | [] => 0
  | a::as => max (f a) (peak f as)

def side (n d : ℕ) (a b : Form) (p c : ℕ) : Form :=
  lit n (d*c) - (times p b + times P a)

def checks (n d : ℕ) (a b : Form) (ps : Prices) : Bool :=
  let bound := side n d a b (peak Prod.fst ps) (peak Prod.snd ps)
  let z := pack n (ps.map Prod.fst)
  let y := pack n (ps.map Prod.snd)
  let w := pack n (ps.map (fun _ => P))
  decide (bound.bound < flag ∧ bound.p < radix^n ∧ bound.q < radix^n) &&
    test (n*ps.length) (b.p*z+a.p*w) (d*ones n*y + b.q*z+a.q*w)

variable {n i j d x y z r s t c p : ℕ} {a b : Form} {ps : Prices}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

theorem peak_le {f : ℕ × ℕ → ℕ} {v : ℕ × ℕ} (h : v ∈ ps) : f v ≤ peak f ps := by
  induction ps with
  | nil => simp at h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with e|e
    · rw [e]
      exact le_max_left _ _
    exact (ih e).trans (le_max_right _ _)

theorem side_p (n d : ℕ) (a b : Form) (x y : ℕ) :
    (side n d a b x y).p = d*y*ones n + (x*b.q + P*a.q) := rfl

theorem side_q (n d : ℕ) (a b : Form) (x y : ℕ) :
    (side n d a b x y).q = x*b.p + P*a.p := zero_add _

theorem side_b (n d : ℕ) (a b : Form) (x y : ℕ) :
    (side n d a b x y).bound = d*y + (x*b.bound + P*a.bound) := rfl

def Safe (n : ℕ) (w : Form) : Prop :=
  w.bound < flag ∧ w.p < radix^n ∧ w.q < radix^n

theorem safe_of_le (h : Safe n (side n d a b r s)) (pr : p ≤ r) (cs : c ≤ s) :
    Safe n (side n d a b p c) := by
  unfold Safe at *
  simp only [side_b,side_p,side_q] at *
  exact ⟨lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ cs)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ pr) _)) h.1,
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cs))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ pr) _)) h.2.1,
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ pr) _) h.2.2⟩

theorem low (hi : i < n) : digit (x + radix^n*y) i = digit x i := by
  rw [← cut_digit _ hi,Nat.add_mul_mod_self_left,cut_digit _ hi]

theorem high (hx : x < radix^n) : digit (x + radix^n*y) (n+i) = digit y i := by
  unfold digit atPos
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
    Nat.div_eq_of_lt hx,zero_add]

theorem section_digit {u v l : ℕ × ℕ → ℕ} (hi : i < n*ps.length) :
    ∃ pc ∈ ps, ∃ r < n, ∀ a b c : ℕ, (∀ q ∈ ps, u q*a+v q*b+l q*c < radix^n) →
      digit (a*pack n (ps.map u) + b*pack n (ps.map v) + c*pack n (ps.map l)) i =
      digit (u pc*a+v pc*b+l pc*c) r := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    have eq (a b c : ℕ) :
        a*pack n ((p::ps).map u)+b*pack n ((p::ps).map v)+c*pack n ((p::ps).map l) =
        u p*a+v p*b+l p*c + radix^n*
        (a*pack n (ps.map u)+b*pack n (ps.map v)+c*pack n (ps.map l)) := by
      simp only [List.map_cons,pack]
      ring
    rcases lt_or_ge i n with h|h
    · refine ⟨p,List.mem_cons_self,i,h,fun a b c _ => ?_⟩
      rw [eq,low h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [List.length_cons,Nat.mul_succ] at hi
    obtain ⟨q,f,r,hr,dq⟩ := ih (show j < n*ps.length by omega)
    refine ⟨q,List.mem_cons_of_mem _ f,r,hr,fun a b c ab => ?_⟩
    rw [eq,high (ab p List.mem_cons_self)]
    exact dq a b c (fun t ht => ab t (List.mem_cons_of_mem _ ht))

end Prophet58.Support.Batch

